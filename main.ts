// Rubik's Cube solver — Kociemba's two-phase algorithm, implemented from scratch.
// Node 22, no dependencies, no network. Deterministic: all budgets are fixed work
// (node counts / solution counts), never the wall clock, no Date, no Math.random.
//
// How it works:
//   Phase 1 (all 18 moves): reach the G1 subgroup — every corner oriented, every edge
//   oriented, and the four E-slice edges inside the E-slice. Coordinates: corner twist
//   (3^7), edge flip (2^11), E-slice positions (C(12,4)). Pruning tables
//   (flip,slice) and (twist,slice) are built by breadth-first search at startup.
//   Phase 2 (U/D quarter turns + half turns only): solve inside G1. Coordinates:
//   corner permutation (8!), U/D edge permutation (8!), E-slice edge permutation (4!).
//   Pruning tables (E-perm, corner-perm) and (E-perm, UD-edge-perm), built by BFS.
//   Several phase-1 solutions are tried and the shortest total is kept, which is what
//   beats a baseline that stops at its first solution.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
const FACES = 'URFDLB';
// One clockwise quarter turn of each face, as cubie permutations / orientation
// deltas (the cube's own move definitions). cp/co: 8 corners; ep/eo: 12 edges.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 moves: move m = face * 3 + power, power 0/1/2 = 1/2/3 quarter turns.
// Composed once from the face turns above.
const M_CP = [];
const M_CO = [];
const M_EP = [];
const M_EO = [];
const INV = []; // inverse move of m
for (let f = 0; f < 6; f++) {
  for (let p = 0; p < 3; p++) {
    const m = f * 3 + p;
    // compose the face turn (p + 1) times
    let cp = [0, 1, 2, 3, 4, 5, 6, 7];
    let co = [0, 0, 0, 0, 0, 0, 0, 0];
    let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let k = 0; k <= p; k++) {
      const ncp = new Array(8);
      const nco = new Array(8);
      const nep = new Array(12);
      const neo = new Array(12);
      for (let to = 0; to < 8; to++) {
        const from = BASIC_CP[f][to];
        ncp[to] = cp[from];
        nco[to] = (co[from] + BASIC_CO[f][to]) % 3;
      }
      for (let to = 0; to < 12; to++) {
        const from = BASIC_EP[f][to];
        nep[to] = ep[from];
        neo[to] = (eo[from] + BASIC_EO[f][to]) % 2;
      }
      cp = ncp; co = nco; ep = nep; eo = neo;
    }
    M_CP.push(cp); M_CO.push(co); M_EP.push(ep); M_EO.push(eo);
    INV.push(f * 3 + (p === 0 ? 2 : p === 1 ? 1 : 0));
  }
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Facelet layout, to read a cube.txt facelet string into cubie form.
// Corner facelets (U9 R1 F3, ...) and edge facelets, 0-based into the 54 letters.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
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
    cp[i] = j;
    co[i] = ori;
  }
  const ep = new Array(12);
  const eo = new Array(12);
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------- combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  for (let k = 0; k <= 12; k++) {
    if (k === 0 || k === n) CNK[n][k] = 1;
    else if (k > n) CNK[n][k] = 0;
    else CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}
// Lehmer-code permutation index (0..n!-1) of an array that is a permutation of 0..n-1.
function permIndex(p) {
  const n = p.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = avail.splice(q, 1)[0];
  }
  return out;
}

// ---------------------------------------------------------------- coordinates
// twist: sum co[i]*3^i, i=0..6 (co[7] is forced). flip: sum eo[i]*2^i, i=0..10.
// slice: rank of the 4 E-slice edge positions (solved = 494).
function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function flipOf(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
// slice rank from the set of E-edge positions, via a 4096-entry mask lookup.
const SLICE_RANK = new Int16Array(4096).fill(-1);
for (let mask = 0; mask < 4096; mask++) {
  let cnt = 0;
  const pos = [];
  for (let p = 0; p < 12; p++) if (mask & (1 << p)) { cnt++; pos.push(p); }
  if (cnt !== 4) continue;
  SLICE_RANK[mask] = CNK[pos[0]][1] + CNK[pos[1]][2] + CNK[pos[2]][3] + CNK[pos[3]][4];
}
const SLICE_SOLVED = 494;
function sliceOf(ep) {
  let mask = 0;
  for (let p = 0; p < 12; p++) if (ep[p] >= 8) mask |= 1 << p;
  return SLICE_RANK[mask];
}
function cornerPermOf(cp) { return permIndex(cp); }
function edgeUDPermOf(ep) { return permIndex(ep.slice(0, 8)); }
function edgeEPermOf(ep) { return permIndex([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]); }

// ---------------------------------------------------------------- move tables
// Each table maps (coordinate, move) -> new coordinate, built once at startup.
function buildTwistMove() {
  const t = new Int16Array(2187 * 18);
  const co = new Array(8);
  for (let idx = 0; idx < 2187; idx++) {
    let v = idx;
    let sum = 0;
    for (let i = 0; i < 7; i++) { co[i] = v % 3; sum += co[i]; v = (v / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      let nt = 0;
      for (let i = 6; i >= 0; i--) nt = nt * 3 + ((co[M_CP[m][i]] + M_CO[m][i]) % 3);
      t[idx * 18 + m] = nt;
    }
  }
  return t;
}
function buildFlipMove() {
  const t = new Int16Array(2048 * 18);
  const eo = new Array(12);
  for (let idx = 0; idx < 2048; idx++) {
    let sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = (idx >> i) & 1; sum += eo[i]; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      let nf = 0;
      for (let i = 10; i >= 0; i--) nf = nf * 2 + ((eo[M_EP[m][i]] + M_EO[m][i]) % 2);
      t[idx * 18 + m] = nf;
    }
  }
  return t;
}
function buildSliceMove() {
  const t = new Int16Array(495 * 18);
  const pos = new Array(4);
  for (let idx = 0; idx < 495; idx++) {
    // unrank the combination
    let v = idx;
    let prev = 12;
    for (let k = 4; k >= 1; k--) {
      let p = k - 1;
      while (CNK[p + 1][k] <= v) p++;
      pos[k - 1] = p;
      v -= CNK[p][k];
      prev = p;
    }
    const set = new Set(pos);
    for (let m = 0; m < 18; m++) {
      let mask = 0;
      for (let to = 0; to < 12; to++) if (set.has(M_EP[m][to])) mask |= 1 << to;
      t[idx * 18 + m] = SLICE_RANK[mask];
    }
  }
  return t;
}
// Phase-2 moves: U, U2, U', D, D2, D', R2, L2, F2, B2 (as move numbers 0..17).
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2_FACE = P2.map((m) => (m / 3) | 0);
function buildCornerMove() {
  const t = new Int32Array(40320 * 10); // perm index reaches 40319: needs 32 bits
  const cp = new Array(8);
  const ncp = new Array(8);
  for (let idx = 0; idx < 40320; idx++) {
    permFromIndex(idx, 8, cp);
    for (let j = 0; j < 10; j++) {
      const m = P2[j];
      for (let to = 0; to < 8; to++) ncp[to] = cp[M_CP[m][to]];
      t[idx * 10 + j] = permIndex(ncp);
    }
  }
  return t;
}
function buildEdgeUDMove() {
  const t = new Int32Array(40320 * 10); // perm index reaches 40319: needs 32 bits
  const ep = new Array(8);
  const nep = new Array(8);
  for (let idx = 0; idx < 40320; idx++) {
    permFromIndex(idx, 8, ep);
    for (let j = 0; j < 10; j++) {
      const m = P2[j];
      for (let to = 0; to < 8; to++) nep[to] = ep[M_EP[m][to]];
      t[idx * 10 + j] = permIndex(nep);
    }
  }
  return t;
}
function buildEdgeEMove() {
  const t = new Int16Array(24 * 10);
  const ep = new Array(4);
  const nep = new Array(4);
  for (let idx = 0; idx < 24; idx++) {
    permFromIndex(idx, 4, ep);
    for (let j = 0; j < 10; j++) {
      const m = P2[j];
      for (let to = 0; to < 4; to++) nep[to] = ep[M_EP[m][8 + to] - 8];
      t[idx * 10 + j] = permIndex(nep);
    }
  }
  return t;
}

// ---------------------------------------------------------------- pruning tables (BFS)
// Generic BFS over pairs (a, b): tables moveA[a*nm+m], moveB[b*nm+m]; start (a0, b0).
// Returns Int8Array of depths, -1 where unreachable (all reachable here).
function bfsPairs(nA, nB, nm, moveA, moveB, a0, b0) {
  const N = nA * nB;
  const depth = new Int8Array(N).fill(-1);
  const queue = new Int32Array(N);
  let head = 0;
  let tail = 0;
  const start = a0 * nB + b0;
  depth[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const s = queue[head++];
    const d = depth[s];
    const a = (s / nB) | 0;
    const b = s % nB;
    for (let m = 0; m < nm; m++) {
      const ns = moveA[a * nm + m] * nB + moveB[b * nm + m];
      if (depth[ns] < 0) {
        depth[ns] = d + 1;
        queue[tail++] = ns;
      }
    }
  }
  return depth;
}

// ---------------------------------------------------------------- solver state
// The working cube, mutated by apply/undo (inverse move).
let CP, CO, EP, EO;
function setCube(c) {
  CP = c.cp.slice(); CO = c.co.slice(); EP = c.ep.slice(); EO = c.eo.slice();
}
function applyMove(m) {
  const ncp = new Array(8);
  const nco = new Array(8);
  const nep = new Array(12);
  const neo = new Array(12);
  for (let to = 0; to < 8; to++) {
    const from = M_CP[m][to];
    ncp[to] = CP[from];
    nco[to] = (CO[from] + M_CO[m][to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = M_EP[m][to];
    nep[to] = EP[from];
    neo[to] = (EO[from] + M_EO[m][to]) % 2;
  }
  CP = ncp; CO = nco; EP = nep; EO = neo;
}

let TWIST_MOVE, FLIP_MOVE, SLICE_MOVE;
let CORNER_MOVE, EDGEUD_MOVE, EDGEE_MOVE;
let FLIP_SLICE, TWIST_SLICE, CORNER_E, EDGEUD_E;

function phase1H(tw, fl, sl) {
  const a = FLIP_SLICE[fl * 495 + sl];
  const b = TWIST_SLICE[tw * 495 + sl];
  return a > b ? a : b;
}
function phase2H(cp, eu, ee) {
  const a = CORNER_E[ee * 40320 + cp];
  const b = EDGEUD_E[ee * 40320 + eu];
  return a > b ? a : b;
}

// ---------------------------------------------------------------- phase 1: IDA* collecting solutions at minimal depth
// Collects up to maxSol solutions (move arrays) of minimal phase-1 length.
// nodes is a {n} counter shared for the work budget.
function phase1Collect(maxSol, nodeBudget) {
  const nodes = { n: 0 };
  const sols = [];
  const path = [];
  const startH = phase1H(twistOf(CO), flipOf(EO), sliceOf(EP));
  let bound = startH;
  // DFS with a bound; returns true when the node budget is spent.
  function dfs(depth, prevFace) {
    if (nodes.n >= nodeBudget) return true;
    nodes.n++;
    const h = phase1H(twistOf(CO), flipOf(EO), sliceOf(EP));
    if (h === 0) {
      // In G1: record the solution at whatever depth it was reached.
      sols.push(path.slice());
      return sols.length >= maxSol;
    }
    if (depth + h > bound) return false;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === prevFace) continue;
      applyMove(m);
      path.push(m);
      if (dfs(depth + 1, f)) { applyMove(INV[m]); path.pop(); return true; }
      applyMove(INV[m]);
      path.pop();
      if (sols.length >= maxSol) return true;
      if (nodes.n >= nodeBudget) return true;
    }
    return false;
  }
  while (bound <= 12 && sols.length < maxSol && nodes.n < nodeBudget) {
    dfs(0, -1);
    if (sols.length > 0) break;
    bound++;
  }
  return { sols, nodes: nodes.n };
}

// ---------------------------------------------------------------- phase 2: IDA* minimal solution
// From a G1 cube (coordinates cp, eu, ee), find the shortest phase-2 move list
// (as P2 indices), up to maxDepth, within nodeBudget. Returns the move list or null.
function phase2Solve(cp0, eu0, ee0, maxDepth, nodeBudget) {
  const nodes = { n: 0 };
  let cp = cp0;
  let eu = eu0;
  let ee = ee0;
  const path = [];
  let bound = phase2H(cp, eu, ee);
  let found = null;
  function dfs(depth, prevFace) {
    if (found !== null || nodes.n >= nodeBudget) return true;
    nodes.n++;
    const h = phase2H(cp, eu, ee);
    if (h === 0) {
      // Solved: record the solution at whatever depth it was reached.
      found = path.slice();
      return true;
    }
    if (depth + h > bound) return false;
    for (let j = 0; j < 10; j++) {
      if (P2_FACE[j] === prevFace) continue;
      const ocp = cp, oeu = eu, oee = ee;
      cp = CORNER_MOVE[cp * 10 + j];
      eu = EDGEUD_MOVE[eu * 10 + j];
      ee = EDGEE_MOVE[ee * 10 + j];
      path.push(j);
      if (dfs(depth + 1, P2_FACE[j])) return true;
      path.pop();
      cp = ocp; eu = oeu; ee = oee;
      if (found !== null || nodes.n >= nodeBudget) return true;
    }
    return false;
  }
  while (bound <= maxDepth && found === null && nodes.n < nodeBudget) {
    dfs(0, -1);
    if (found !== null) break;
    bound++;
  }
  return found === null ? null : { p2: found, nodes: nodes.n };
}

// ---------------------------------------------------------------- solve one cube
// Work budgets (fixed counts, so the run is deterministic):
//   up to 8 phase-1 solutions at minimal depth, 400k phase-1 nodes;
//   up to 300k phase-2 nodes per phase-1 solution; if the best total is still
//   above 21, also try phase-1 depth + 1 (up to 4 solutions).
function solveCube(cube) {
  setCube(cube);
  let best = null; // {moves, len}
  const trySols = (sols) => {
    for (const p1 of sols) {
      for (const m of p1) applyMove(m);
      const cp = cornerPermOf(CP);
      const eu = edgeUDPermOf(EP);
      const ee = edgeEPermOf(EP);
      const r2 = phase2Solve(cp, eu, ee, 18, 2000000);
      for (let i = p1.length - 1; i >= 0; i--) applyMove(INV[p1[i]]);
      if (r2 === null) continue;
      const moves = p1.concat(r2.p2.map((j) => P2[j]));
      const len = moves.length;
      if (best === null || len < best.len) best = { moves, len };
      if (best.len <= 19) return true; // good enough, stop early
    }
    return false;
  };
  const r1 = phase1Collect(25, 800000);
  if (r1.sols.length === 0) {
    const r1c = phase1Collect(1, 800000);
    if (r1c.sols.length > 0) trySols(r1c.sols);
    return best === null ? [] : best.moves;
  }
  trySols(r1.sols);
  const d1 = r1.sols[0].length;
  // A longer phase 1 can give a much shorter phase 2: try depth + 1 and + 2.
  if (best === null || best.len > 20) {
    if (d1 < 12) {
      const r1b = phase1CollectAt(d1 + 1, 15, 1000000);
      if (r1b.sols.length > 0) trySols(r1b.sols);
    }
  }
  if (best === null || best.len > 21) {
    if (d1 < 11) {
      const r1c = phase1CollectAt(d1 + 2, 15, 1000000);
      if (r1c.sols.length > 0) trySols(r1c.sols);
    }
  }
  if (best === null) {
    const r1d = phase1Collect(1, 800000);
    if (r1d.sols.length > 0) trySols(r1d.sols);
  }
  return best === null ? [] : best.moves;
}

// Phase-1 collection at one fixed depth (for the depth+1 retry).
function phase1CollectAt(depth, maxSol, nodeBudget) {
  const nodes = { n: 0 };
  const sols = [];
  const path = [];
  function dfs(d, prevFace) {
    if (nodes.n >= nodeBudget || sols.length >= maxSol) return true;
    nodes.n++;
    const h = phase1H(twistOf(CO), flipOf(EO), sliceOf(EP));
    if (h === 0) {
      sols.push(path.slice());
      return sols.length >= maxSol;
    }
    if (d + h > depth) return false;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === prevFace) continue;
      applyMove(m);
      path.push(m);
      if (dfs(d + 1, f)) { applyMove(INV[m]); path.pop(); return true; }
      applyMove(INV[m]);
      path.pop();
      if (sols.length >= maxSol || nodes.n >= nodeBudget) return true;
    }
    return false;
  }
  dfs(0, -1);
  return { sols, nodes: nodes.n };
}

// ---------------------------------------------------------------- main
function main() {
  // Build the move tables and pruning tables once.
  TWIST_MOVE = buildTwistMove();
  FLIP_MOVE = buildFlipMove();
  SLICE_MOVE = buildSliceMove();
  CORNER_MOVE = buildCornerMove();
  EDGEUD_MOVE = buildEdgeUDMove();
  EDGEE_MOVE = buildEdgeEMove();
  FLIP_SLICE = bfsPairs(2048, 495, 18, FLIP_MOVE, SLICE_MOVE, 0, SLICE_SOLVED);
  TWIST_SLICE = bfsPairs(2187, 495, 18, TWIST_MOVE, SLICE_MOVE, 0, SLICE_SOLVED);
  CORNER_E = bfsPairs(24, 40320, 10, EDGEE_MOVE, CORNER_MOVE, 0, 0);
  EDGEUD_E = bfsPairs(24, 40320, 10, EDGEE_MOVE, EDGEUD_MOVE, 0, 0);

  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    const moves = solveCube(cube);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}

main();
