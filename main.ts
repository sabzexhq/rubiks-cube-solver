// Rubik's Cube solver — Kociemba two-phase algorithm, written from scratch.
//
// Phase 1 drives the cube into the <U,D,R2,L2,F2,B2> subgroup (all edges and
// corners oriented, middle-slice edges in the slice); phase 2 solves inside
// it. Both phases are IDA* over Kociemba coordinates with pruning tables
// built at startup by breadth-first search. Search budgets are node counts,
// never the clock, so two runs write identical bytes.
//
// Input:  /input/<id>/cube.txt (54-letter Kociemba facelet string)
// Output: /output/<id>/solution.txt (moves separated by spaces, HTM)
import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const DEBUG = process.env.MAKEFUN_DEBUG === '1';

// ---------------------------------------------------------------- cube model
// Corners: 0 URF, 1 UFL, 2 ULB, 3 UBR, 4 DFR, 5 DLF, 6 DBL, 7 DRB.
// Edges:   0 UR, 1 UF, 2 UL, 3 UB, 4 DR, 5 DF, 6 DL, 7 DB, 8 FR, 9 FL, 10 BL, 11 BR.
// A cube is {cp, co, ep, eo}. A move transform T acts as:
//   new.cp[to] = old.cp[T.cp[to]], new.co[to] = (old.co[T.cp[to]] + T.co[to]) % 3
//   new.ep[to] = old.ep[T.ep[to]], new.eo[to] = (old.eo[T.ep[to]] + T.eo[to]) % 2
// i.e. T.cp[to] is the old position of the cubie that ends up at `to`.
// The six quarter turns below were derived by hand from the geometry of the
// cube (each face's four corners/edges cycle, orientation counted with the
// U/D sticker as reference; R/L turns twist corners, F/B turns flip edges).
const FACES = 'URFDLB';
const BASIC = [
  // U
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // R
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // F
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  // D
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // L
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // B
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Compose "apply a, then b".
function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

const IDENTITY = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };

// The 18 moves: move m = face*3 + power, power 0 = quarter, 1 = half, 2 = counter.
const MOVE18 = [];
for (let f = 0; f < 6; f++) {
  let t = IDENTITY;
  for (let p = 0; p < 3; p++) { t = composeMove(t, BASIC[f]); MOVE18.push(t); }
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
function applyMove(c, m) {
  const t = MOVE18[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = c.cp[t.cp[i]]; co[i] = (c.co[t.cp[i]] + t.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = c.ep[t.ep[i]]; eo[i] = (c.eo[t.ep[i]] + t.eo[i]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  return c;
}
function applyMoves(c, moves) { for (const m of moves) applyMove(c, m); return c; }
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ------------------------------------------------------------ facelet string
// Kociemba order, faces U,R,F,D,L,B, nine facelets each, row by row.
// Corner facelets: [U/D facelet, then the other two]; edge facelets likewise
// with the U/D (or F/B for slice edges) facelet first.
const fl = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FACELET = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function parseFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = cloneCube(IDENTITY);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++)
    out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++)
    out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

// ------------------------------------------------------- whole-cube relabeling
// Rename the faces by a rotation sigma (a permutation of the six faces that
// preserves handedness). The relabeled cube is the same cube with its faces
// renamed, so the solver's U/D phase-1 axis becomes a different axis of the
// original cube (F/B or R/L). Relabeling is a group isomorphism: a solution
// of the relabeled cube maps back to a solution of the original by renaming
// each move's face with sigma^-1 (powers unchanged, rotations preserve them).
// The facelet-position map is derived from the corner/edge tables: a facelet
// of the cubie with faces (a,b,c) moves to the facelet on face sigma(f) of
// the cubie with faces (sigma(a),sigma(b),sigma(c)).
const SIGMA_FB = [2, 1, 3, 5, 4, 0]; // U->F, R->R, F->D, D->B, L->L, B->U (axis F/B)
const SIGMA_RL = [1, 3, 2, 4, 0, 5]; // U->R, R->D, F->F, D->L, L->U, B->B (axis R/L)

function buildPosMap(sigma) {
  const pos = new Array(54);
  for (let f = 0; f < 6; f++) pos[9 * f + 4] = 9 * sigma[f] + 4;
  for (let i = 0; i < 8; i++) {
    const faces = CORNER_COLOR[i].split('').map((ch) => FACES[sigma[FACES.indexOf(ch)]]);
    const ni = CORNER_COLOR.findIndex((cc) => {
      const set = new Set(cc.split(''));
      return faces.every((x) => set.has(x));
    });
    for (let j = 0; j < 3; j++) {
      const p = CORNER_FACELET[i][j];
      const nf = sigma[(p / 9) | 0];
      let jp = -1;
      for (let k = 0; k < 3; k++) if (((CORNER_FACELET[ni][k] / 9) | 0) === nf) jp = k;
      pos[p] = CORNER_FACELET[ni][jp];
    }
  }
  for (let i = 0; i < 12; i++) {
    const faces = EDGE_COLOR[i].split('').map((ch) => FACES[sigma[FACES.indexOf(ch)]]);
    const ni = EDGE_COLOR.findIndex((ec) => {
      const set = new Set(ec.split(''));
      return faces.every((x) => set.has(x));
    });
    for (let j = 0; j < 2; j++) {
      const p = EDGE_FACELET[i][j];
      const nf = sigma[(p / 9) | 0];
      let jp = -1;
      for (let k = 0; k < 2; k++) if (((EDGE_FACELET[ni][k] / 9) | 0) === nf) jp = k;
      pos[p] = EDGE_FACELET[ni][jp];
    }
  }
  return pos;
}
function invertSigma(sigma) {
  const inv = new Array(6);
  for (let f = 0; f < 6; f++) inv[sigma[f]] = f;
  return inv;
}
const POSMAP_FB = buildPosMap(SIGMA_FB);
const POSMAP_RL = buildPosMap(SIGMA_RL);
const INV_FB = invertSigma(SIGMA_FB);
const INV_RL = invertSigma(SIGMA_RL);

function relabelCube(cube, sigma, posMap) {
  const s = toFacelets(cube);
  const out = new Array(54);
  for (let p = 0; p < 54; p++) out[posMap[p]] = FACES[sigma[FACES.indexOf(s[p])]];
  return parseFacelets(out.join(''));
}
function mapMovesBack(moves, invSigma) {
  return moves.map((m) => invSigma[(m / 3) | 0] * 3 + (m % 3));
}

// ---------------------------------------------------------------- coordinates
// Phase 1: twist (corner orientation, 3^7 = 2187), flip (edge orientation,
// 2^11 = 2048), slice (which 4 of the 12 edge slots hold the middle-slice
// edges FR/FL/BL/BR, C(12,4) = 495).
// Phase 2: corner permutation (8! = 40320), edge permutation of the 8 U/D
// edges (8! = 40320), slice-edge permutation (4! = 24).
const C = [];
for (let n = 0; n <= 12; n++) { C[n] = []; for (let k = 0; k <= 12; k++) C[n][k] = (k < 0 || k > n) ? 0 : (k === 0 || k === n) ? 1 : C[n - 1][k - 1] + C[n - 1][k]; }
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

function twistIndex(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function twistDecode(t, co) {
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function flipIndex(eo) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f; }
function flipDecode(f, eo) {
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f % 2; s += eo[i]; f = (f / 2) | 0; }
  eo[11] = s % 2;
}
// Combination rank of the 4 slice-edge slots (0 = solved, 494 = slots 0..3).
function sliceIndex(ep) {
  let idx = 0, k = 4;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { idx += C[11 - i][k]; k--; }
  return idx;
}
function sliceUnrank(idx, slots) {
  let k = 4, n = 0;
  for (let i = 0; i < 12 && k > 0; i++) {
    const c = C[11 - i][k];
    if (idx >= c) { idx -= c; slots[n++] = i; k--; }
  }
}
// Factorial (Lehmer) code of a permutation array.
function permIndex(a) {
  const n = a.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    idx += smaller * FACT[n - 1 - i];
  }
  return idx;
}
function permDecode(idx, n, a) {
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    let c = -1;
    for (let v = 0; v < n; v++) if (!used[v]) { c++; if (c === d) { a[i] = v; used[v] = true; break; } }
  }
}

// ------------------------------------------------------- coordinate move tables
// Built by construction: for each coordinate value, build a representative
// cube carrying it, apply the move, read the new coordinate back.
let TW_M, FL_M, SL_M, CP_M, EP_M, SP_M; // move tables
let TW_SL, FL_SL, CP_SL, EP_SL;        // pruning tables

function buildMoveTables() {
  TW_M = new Uint16Array(2187 * 18);
  FL_M = new Uint16Array(2048 * 18);
  SL_M = new Uint16Array(495 * 18);
  CP_M = new Uint16Array(40320 * 10);
  EP_M = new Uint16Array(40320 * 10);
  SP_M = new Uint8Array(24 * 10);

  const co = new Array(8), eo = new Array(12);
  const cp = new Array(8), ep = new Array(12);
  const slots = new Array(4);
  for (let t = 0; t < 2187; t++) {
    twistDecode(t, co);
    const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: co.slice(), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
    for (let m = 0; m < 18; m++) { const d = cloneCube(c); applyMove(d, m); TW_M[t * 18 + m] = twistIndex(d.co); }
  }
  for (let f = 0; f < 2048; f++) {
    flipDecode(f, eo);
    const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: eo.slice() };
    for (let m = 0; m < 18; m++) { const d = cloneCube(c); applyMove(d, m); FL_M[f * 18 + m] = flipIndex(d.eo); }
  }
  for (let s = 0; s < 495; s++) {
    sliceUnrank(s, slots);
    const e = new Array(12);
    let si = 0, ni = 0;
    for (let i = 0; i < 12; i++) { if (si < 4 && slots[si] === i) { e[i] = 8 + si; si++; } else { e[i] = ni++; } }
    const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: e, eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
    for (let m = 0; m < 18; m++) { const d = cloneCube(c); applyMove(d, m); SL_M[s * 18 + m] = sliceIndex(d.ep); }
  }
  // Phase-2 moves: U,U2,U',D,D2,D',R2,L2,F2,B2 (18-move indices).
  const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
  for (let p = 0; p < 40320; p++) {
    permDecode(p, 8, cp);
    const c = { cp: cp.slice(), co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
    for (let k = 0; k < 10; k++) { const d = cloneCube(c); applyMove(d, P2[k]); CP_M[p * 10 + k] = permIndex(d.cp); }
  }
  for (let p = 0; p < 40320; p++) {
    permDecode(p, 8, ep);
    const e = ep.slice(); e.push(8, 9, 10, 11);
    const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: e, eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
    for (let k = 0; k < 10; k++) { const d = cloneCube(c); applyMove(d, P2[k]); EP_M[p * 10 + k] = permIndex(d.ep.slice(0, 8)); }
  }
  for (let p = 0; p < 24; p++) {
    permDecode(p, 4, ep);
    const e = [0, 1, 2, 3, 4, 5, 6, 7, 8 + ep[0], 8 + ep[1], 8 + ep[2], 8 + ep[3]];
    const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: e, eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
    for (let k = 0; k < 10; k++) {
      const d = cloneCube(c); applyMove(d, P2[k]);
      SP_M[p * 10 + k] = permIndex([d.ep[8] - 8, d.ep[9] - 8, d.ep[10] - 8, d.ep[11] - 8]);
    }
  }
}

// ------------------------------------------------------------ pruning tables
// Breadth-first search over a pair of coordinates; value = distance to solved.
function buildPrun(sizeA, sizeB, moveA, moveB, nMoves) {
  const total = sizeA * sizeB;
  const prun = new Uint8Array(total);
  prun.fill(255);
  const q = new Int32Array(total);
  let head = 0, tail = 0;
  prun[0] = 0; q[tail++] = 0;
  let depth = 0;
  while (head < tail) {
    const levelEnd = tail;
    depth++;
    while (head < levelEnd) {
      const idx = q[head++];
      const a = (idx / sizeB) | 0, b = idx % sizeB;
      const baseA = a * nMoves, baseB = b * nMoves;
      for (let m = 0; m < nMoves; m++) {
        const ni = moveA[baseA + m] * sizeB + moveB[baseB + m];
        if (prun[ni] === 255) { prun[ni] = depth; q[tail++] = ni; }
      }
    }
    if (depth > 40) break; // safety; real depths are <= 18
  }
  return prun;
}

function buildPruningTables() {
  TW_SL = buildPrun(2187, 495, TW_M, SL_M, 18);
  FL_SL = buildPrun(2048, 495, FL_M, SL_M, 18);
  CP_SL = buildPrun(40320, 24, CP_M, SP_M, 10);
  EP_SL = buildPrun(40320, 24, EP_M, SP_M, 10);
}

// --------------------------------------------------------------------- search
// Move pruning (complete: every sequence has an equivalent canonical form):
// never two moves of the same face in a row, and of an opposite face pair
// (U/D, R/L, F/B) only one order (U before D, R before L, F before B).
// Phase-2 moves and their faces.
const P2M = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2F = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];

function nextFaceAllowed(lastFace, f) {
  if (f === lastFace) return false;
  if (lastFace === 3 && f === 0) return false;
  if (lastFace === 4 && f === 1) return false;
  if (lastFace === 5 && f === 2) return false;
  return true;
}
function budgetTick(b) {
  b.n++; b.cubeN++;
  if (b.n > b.max || b.cubeN > b.cubeMax || b.cubeN > b.cap) { b.exhausted = true; return false; }
  return true;
}

// Phase-1 DFS. Collects up to maxSols solutions (arrays of 18-move indices)
// of exactly `limit` moves. Returns 1 when maxSols reached, 2 when the
// budget ran out, 0 otherwise.
function dfs1(tw, fl, sl, depth, limit, path, lastFace, sols, maxSols, b) {
  if (b.exhausted) return 2;
  const h1 = TW_SL[tw * 495 + sl], h2 = FL_SL[fl * 495 + sl];
  const h = h1 > h2 ? h1 : h2;
  if (depth + h > limit) return 0;
  if (depth === limit) {
    if (tw === 0 && fl === 0 && sl === 0) {
      sols.push(path.slice(0, depth));
      return sols.length >= maxSols ? 1 : 0;
    }
    return 0;
  }
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (!nextFaceAllowed(lastFace, f)) continue;
    if (!budgetTick(b)) return 2;
    b.n1++;
    path[depth] = m;
    const r = dfs1(TW_M[tw * 18 + m], FL_M[fl * 18 + m], SL_M[sl * 18 + m],
      depth + 1, limit, path, f, sols, maxSols, b);
    if (r !== 0) return r;
  }
  return 0;
}

// Phase-2 DFS: first solution of length at most `limit` (solved is checked at
// every node, so a shorter solution is returned when the DFS meets one).
// Returns an array of 18-move indices, or null. Budget exhaustion sets
// b.exhausted.
function dfs2(cp, ep, sp, depth, limit, path, lastFace, b) {
  if (b.exhausted) return null;
  if (cp === 0 && ep === 0 && sp === 0) return path.slice(0, depth);
  const h1 = CP_SL[cp * 24 + sp], h2 = EP_SL[ep * 24 + sp];
  const h = h1 > h2 ? h1 : h2;
  if (depth + h > limit) return null;
  if (depth === limit) return null;
  for (let k = 0; k < 10; k++) {
    const f = P2F[k];
    if (!nextFaceAllowed(lastFace, f)) continue;
    if (!budgetTick(b)) return null;
    b.n2++;
    path[depth] = P2M[k];
    const r = dfs2(CP_M[cp * 10 + k], EP_M[ep * 10 + k], SP_M[sp * 10 + k],
      depth + 1, limit, path, f, b);
    if (r) return r;
    if (b.exhausted) return null;
  }
  return null;
}

// Phase-2 search for one phase-1 solution: single-limit DFS.
function phase2For(cube, s1, limit, b) {
  const c2 = applyMoves(cloneCube(cube), s1);
  const cp = permIndex(c2.cp), ep = permIndex(c2.ep.slice(0, 8));
  const sp = permIndex([c2.ep[8] - 8, c2.ep[9] - 8, c2.ep[10] - 8, c2.ep[11] - 8]);
  return dfs2(cp, ep, sp, 0, limit, new Array(20), -1, b);
}

// Enumerate phase-1 solutions of one depth; each is checked with a phase-2
// limit that only admits a strictly better total than `best`.
function improveAtDepth(cube, tw, fl, sl, d1, maxSols, best, b) {
  const sols = [];
  dfs1(tw, fl, sl, 0, d1, new Array(14), -1, sols, maxSols, b);
  for (const s1 of sols) {
    if (b.exhausted || best.length <= 20) return best;
    const limit = best.length - d1 - 1;
    if (limit < 0) continue;
    const c2 = applyMoves(cloneCube(cube), s1);
    const cp = permIndex(c2.cp), ep = permIndex(c2.ep.slice(0, 8));
    const sp = permIndex([c2.ep[8] - 8, c2.ep[9] - 8, c2.ep[10] - 8, c2.ep[11] - 8]);
    const h2 = Math.max(CP_SL[cp * 24 + sp], EP_SL[ep * 24 + sp]);
    if (d1 + h2 >= best.length) continue;
    const s2 = dfs2(cp, ep, sp, 0, limit, new Array(20), -1, b);
    if (s2) {
      const total = s1.concat(s2);
      if (total.length < best.length) best = total;
    }
    if (b.exhausted) return best;
  }
  return best;
}

// ------------------------------------------------------------ simplification
// Merge adjacent same-face moves; drop A B A' where A,B are opposite faces
// (they commute, so A B A' = B). Repeat to a fixpoint.
function simplify(moves) {
  let cur = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < cur.length; i++) {
      if (((cur[i] / 3) | 0) === ((cur[i + 1] / 3) | 0)) {
        const total = (cur[i] % 3 + cur[i + 1] % 3 + 2) % 4;
        if (total === 0) cur.splice(i, 2);
        else cur.splice(i, 2, ((cur[i] / 3) | 0) * 3 + (total - 1));
        changed = true;
        break;
      }
    }
    if (changed) continue;
    for (let i = 0; i + 2 < cur.length; i++) {
      const f0 = (cur[i] / 3) | 0, f1 = (cur[i + 1] / 3) | 0, f2 = (cur[i + 2] / 3) | 0;
      const opp = (f0 === 0 && f1 === 3) || (f0 === 3 && f1 === 0) ||
        (f0 === 1 && f1 === 4) || (f0 === 4 && f1 === 1) ||
        (f0 === 2 && f1 === 5) || (f0 === 5 && f1 === 2);
      if (opp && f0 === f2 && (cur[i] % 3 + cur[i + 2] % 3 + 2) % 4 === 0) {
        cur.splice(i, 3, cur[i + 1]);
        changed = true;
        break;
      }
    }
  }
  return cur;
}

// ---------------------------------------------------------------------- solve
// Node budgets (deterministic): quality search per cube and across the set.
// Ten cubes share the global budget; the per-cube cap keeps one hard cube
// from starving the rest. The caps bound total work, so wall time is bounded
// even on a slower grader (the run is ~3 s on this machine at 32M nodes).
const PER_CUBE_NODES = 6000000;
const GLOBAL_NODES = 60000000;

function solveCube(cube, b, axisCap) {
  const startN = b.cubeN;
  b.cap = startN + axisCap;
  const tw = twistIndex(cube.co), fl = flipIndex(cube.eo), sl = sliceIndex(cube.ep);
  const h1 = Math.max(TW_SL[tw * 495 + sl], FL_SL[fl * 495 + sl]);
  // Phase A: an initial solution — the first phase-1 solutions at minimal
  // depth, each with a loose single-limit phase-2 search.
  let d1min = -1;
  let best = null;
  for (let d = h1; d <= 12 && !best; d++) {
    const sols = [];
    dfs1(tw, fl, sl, 0, d, new Array(14), -1, sols, 25, b);
    if (sols.length) {
      d1min = d;
      for (const s1 of sols) {
        const s2 = phase2For(cube, s1, 13, b);
        if (s2) { best = s1.concat(s2); break; }
        if (b.exhausted) break;
      }
    }
    if (b.exhausted) break;
  }
  if (!best) return null;
  // Phase B: improve by enumerating phase-1 solutions at several depths,
  // each checked with a phase-2 limit that only admits a strictly better total.
  // 20 moves is a good result; stop there to save budget for harder cubes.
  const depths = [11, 12, 10, 13];
  const caps = { 10: 1000, 11: 5000, 12: 10000, 13: 800 };
  for (const d1 of depths) {
    if (best.length <= 20 || b.exhausted) break;
    if (d1 < d1min || d1 > 13) continue;
    best = improveAtDepth(cube, tw, fl, sl, d1, caps[d1], best, b);
  }
  if (DEBUG) console.error(`  d1min=${d1min} best=${best.length} n1=${b.n1} n2=${b.n2} exhausted=${b.exhausted}`);
  return best;
}

// Solve with up to three phase-1 axes (U/D, then F/B, then R/L), stopping
// once a 20-move solution is found. Each axis is an independent draw, so
// extra axes are extra chances at a short total. A mapped-back solution is
// only accepted after it is verified against the original cube.
function solveWithAxes(cube, b) {
  let best = solveCube(cube, b, 3000000);
  if (best) {
    const s = simplify(best);
    if (isSolved(applyMoves(cloneCube(cube), s))) best = s;
    else if (!isSolved(applyMoves(cloneCube(cube), best))) best = null;
  }
  if (best && best.length <= 20) return best;
  const axes = [
    { sigma: SIGMA_FB, pos: POSMAP_FB, inv: INV_FB, cap: 1800000 },
    { sigma: SIGMA_RL, pos: POSMAP_RL, inv: INV_RL, cap: 1200000 },
  ];
  for (const ax of axes) {
    if (best && best.length <= 20) break;
    // A new axis gets a fresh slice of the per-cube budget; only the hard
    // per-cube / global caps stop the search outright.
    if (b.cubeN >= b.cubeMax || b.n >= b.max) break;
    b.exhausted = false;
    const rc = relabelCube(cube, ax.sigma, ax.pos);
    if (!rc) continue;
    const sol = solveCube(rc, b, ax.cap);
    if (!sol) continue;
    const mapped = mapMovesBack(sol, ax.inv);
    const simple = simplify(mapped);
    if (isSolved(applyMoves(cloneCube(cube), simple))) {
      if (!best || simple.length < best.length) best = simple;
    } else if (isSolved(applyMoves(cloneCube(cube), mapped))) {
      if (!best || mapped.length < best.length) best = mapped;
    }
  }
  return best;
}

// Emergency path: first phase-1 solution, then a loose phase-2 search with a
// generous depth cap. Only used if the quality search found nothing.
function emergencySolve(cube) {
  const b = { n: 0, max: 4000000, cubeN: 0, cubeMax: 4000000, cap: 4000000, exhausted: false, n1: 0, n2: 0 };
  const tw = twistIndex(cube.co), fl = flipIndex(cube.eo), sl = sliceIndex(cube.ep);
  const h1 = Math.max(TW_SL[tw * 495 + sl], FL_SL[fl * 495 + sl]);
  for (let d = h1; d <= 12; d++) {
    const sols = [];
    dfs1(tw, fl, sl, 0, d, new Array(14), -1, sols, 1, b);
    if (!sols.length) { if (b.exhausted) return null; continue; }
    const s2 = phase2For(cube, sols[0], 18, b);
    if (s2) return sols[0].concat(s2);
    if (b.exhausted) return null;
  }
  return null;
}

// --------------------------------------------------------------------- driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildMoveTables();
buildPruningTables();

const budget = { n: 0, max: GLOBAL_NODES, cubeN: 0, cubeMax: PER_CUBE_NODES, cap: PER_CUBE_NODES, exhausted: false, n1: 0, n2: 0 };
for (const id of readdirSync(I).sort()) {
  const dir = join(I, id);
  let st;
  try { st = statSync(dir); } catch { continue; }
  if (!st.isDirectory()) continue;
  const facelets = readFileSync(join(dir, 'cube.txt'), 'utf8').trim();
  const cube = parseFacelets(facelets);
  budget.cubeN = 0;
  budget.exhausted = false;
  budget.cap = PER_CUBE_NODES;
  budget.n1 = 0; budget.n2 = 0;
  let moves = null;
  try {
    if (cube) {
      moves = solveWithAxes(cube, budget);
      if (moves && !isSolved(applyMoves(cloneCube(cube), moves))) moves = null;
      if (!moves) {
        const em = emergencySolve(cube);
        if (em && isSolved(applyMoves(cloneCube(cube), em))) moves = em;
      }
    }
  } catch { moves = null; }
  if (DEBUG) console.error(`${id}: ${moves ? moves.length + ' moves, nodes=' + budget.n : 'FAILED'}`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves ? moves.map(moveName).join(' ') + '\n' : '\n');
}
