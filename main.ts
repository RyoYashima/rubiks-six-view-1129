// Two-phase Rubik's cube solver searching six views (three axes, each cube and its inverse) for short solutions.
// Work is bounded by node counts only, so every run gives the same answers.
import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL = 1.5e8; // search nodes for the whole set

// ---- facelet geometry: each face's outward normal, right and down vectors as seen from outside
const NRM = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const RGT = [[1, 0, 0], [0, 0, -1], [1, 0, 0], [1, 0, 0], [0, 0, 1], [-1, 0, 0]];
const DWN = [[0, 0, 1], [0, -1, 0], [0, -1, 0], [0, 0, -1], [0, -1, 0], [0, -1, 0]];
const POS = [], NOR = [], KEY = new Map();
const key = (p, n) => ((p[0] + 1) * 9 + (p[1] + 1) * 3 + p[2] + 1) * 27 + (n[0] + 1) * 9 + (n[1] + 1) * 3 + n[2] + 1;
for (let i = 0; i < 54; i++) {
  const f = (i / 9) | 0, r = ((i % 9) / 3) | 0, c = i % 3, p = [];
  for (let a = 0; a < 3; a++) p.push(NRM[f][a] + (c - 1) * RGT[f][a] + (r - 1) * DWN[f][a]);
  POS.push(p); NOR.push(NRM[f]); KEY.set(key(p, NRM[f]), i);
}
const dot = (u, v) => u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
// clockwise quarter turn about n as seen from outside: v -> (v.n)n - n x v
const cw = (n, v) => { const d = dot(n, v); return [d * n[0] - (n[1] * v[2] - n[2] * v[1]), d * n[1] - (n[2] * v[0] - n[0] * v[2]), d * n[2] - (n[0] * v[1] - n[1] * v[0])]; };
const faceOf = (n) => NRM.findIndex((m) => m[0] === n[0] && m[1] === n[1] && m[2] === n[2]);
// facelet permutation of each face's clockwise turn: sticker at i goes to TURN[f][i]
const TURN = NRM.map((n) => POS.map((p, i) => (dot(p, n) === 1 ? KEY.get(key(cw(n, p), cw(n, NOR[i]))) : i)));
// whole-cube rotation about the URF-DBL diagonal: x->y->z->x (R goes to U)
const rot = (v) => [v[2], v[0], v[1]];
const ROT = POS.map((p, i) => KEY.get(key(rot(p), rot(NOR[i]))));
const SIG = NRM.map((n) => faceOf(rot(n)));
const SIGI = SIG.map((_, f) => SIG.indexOf(f));
const rotFacelets = (s) => { const t = []; for (let i = 0; i < 54; i++) t[ROT[i]] = SIG[s[i]]; return t; };

// ---- cubies: corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const fc = (i) => (i / 9) | 0;
// a cube is a flat array: cp[0..8) co[8..16) ep[16..28) eo[28..40)
function parse(s) {
  const x = new Array(40).fill(0);
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CF[i][o]] % 3) o++;
    const a = s[CF[i][(o + 1) % 3]], b = s[CF[i][(o + 2) % 3]];
    const j = CF.findIndex((q) => fc(q[1]) === a && fc(q[2]) === b);
    if (j < 0) return null;
    x[i] = j; x[8 + i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = EF.findIndex((q) => fc(q[0]) === a && fc(q[1]) === b), o = 0;
    if (j < 0) { j = EF.findIndex((q) => fc(q[0]) === b && fc(q[1]) === a); o = 1; }
    if (j < 0) return null;
    x[16 + i] = j; x[28 + i] = o;
  }
  return x;
}
function mul(a, b) {
  const r = new Array(40);
  for (let i = 0; i < 8; i++) { r[i] = a[b[i]]; r[8 + i] = (a[8 + b[i]] + b[8 + i]) % 3; }
  for (let i = 0; i < 12; i++) { r[16 + i] = a[16 + b[16 + i]]; r[28 + i] = (a[28 + b[16 + i]] + b[28 + i]) % 2; }
  return r;
}
function inv(a) {
  const r = new Array(40);
  for (let i = 0; i < 8; i++) { r[a[i]] = i; r[8 + a[i]] = (3 - a[8 + i]) % 3; }
  for (let i = 0; i < 12; i++) { r[16 + a[16 + i]] = i; r[28 + a[16 + i]] = a[28 + i]; }
  return r;
}
const SOLVED = Array.from({ length: 54 }, (_, i) => fc(i));
const ID = parse(SOLVED);
const MV = [];
for (let f = 0; f < 6; f++) {
  const s = []; for (let i = 0; i < 54; i++) s[TURN[f][i]] = SOLVED[i];
  const q = parse(s); MV.push(q, mul(q, q), mul(mul(q, q), q));
}
const isId = (x) => x.every((v, i) => v === ID[i]);

// ---- coordinates (each 0 on the solved cube)
function rank(a) { let r = 0; for (let i = 0; i < a.length; i++) { let c = 0; for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) c++; r = r * (a.length - i) + c; } return r; }
const binom = (n, k) => { let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return r; };
const twist = (x) => { let r = 0; for (let i = 6; i >= 0; i--) r = r * 3 + x[8 + i]; return r; };
const flip = (x) => { let r = 0; for (let i = 10; i >= 0; i--) r = r * 2 + x[28 + i]; return r; };
const cperm = (x) => rank(x.slice(0, 8));
const eperm = (x) => rank(x.slice(16, 24));
// positions and order of edges lo..lo+3 among the 12 places: 495 x 24
const four = (lo) => (x) => {
  let comb = 0, k = 0; const p = [];
  for (let t = 0; t < 12; t++) { const e = x[16 + ((t + lo) % 12)] - lo; if (e >= 0 && e < 4) { k++; comb += binom(t, k); p.push(e); } }
  return comb * 24 + rank(p);
};
const ALL = [...Array(18).keys()];
const P2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
function moveTable(n, enc, moves, each) {
  const T = new Uint16Array(n * 18), seen = new Uint8Array(n), q = [ID];
  seen[0] = 1;
  for (let h = 0; h < q.length; h++) {
    const x = q[h], c = enc(x);
    if (each) each(x, c);
    for (const m of moves) { const y = mul(x, MV[m]), d = enc(y); T[c * 18 + m] = d; if (!seen[d]) { seen[d] = 1; q.push(y); } }
  }
  return T;
}
const packer = (P, lo) => (x, c) => { let k = 0; for (let p = 0; p < 12; p++) { const e = x[16 + p] - lo; if (e >= 0 && e < 4) k |= p << (4 * e); } P[c] = k; };
const TW = moveTable(2187, twist, ALL), FL = moveTable(2048, flip, ALL), SL = moveTable(11880, four(8), ALL);
const CP = moveTable(40320, cperm, ALL), EP = moveTable(40320, eperm, P2);
const PKU = new Int32Array(11880), PKD = new Int32Array(11880);
const UE = moveTable(11880, four(0), ALL, packer(PKU, 0)), DE = moveTable(11880, four(4), ALL, packer(PKD, 4));
const CM = new Uint16Array(495 * 18);
for (let c = 0; c < 495; c++) for (let m = 0; m < 18; m++) CM[c * 18 + m] = (SL[c * 24 * 18 + m] / 24) | 0;
function pruneTable(na, nb, A, B, moves) {
  const n = na * nb, P = new Uint8Array(n).fill(255);
  P[0] = 0;
  for (let d = 0, added = 1; added; d++) {
    added = 0;
    for (let i = 0; i < n; i++) {
      if (P[i] !== d) continue;
      const a = ((i / nb) | 0) * 18, b = (i % nb) * 18;
      for (const m of moves) { const j = A[a + m] * nb + B[b + m]; if (P[j] === 255) { P[j] = d + 1; added++; } }
    }
  }
  return P;
}
const TS = pruneTable(2187, 495, TW, CM, ALL), FS = pruneTable(2048, 495, FL, CM, ALL), TF = pruneTable(2187, 2048, TW, FL, ALL);
const CS = pruneTable(40320, 24, CP, SL, P2), ES = pruneTable(40320, 24, EP, SL, P2);

// ---- search
const path = new Int8Array(40), path2 = new Int8Array(40), tmp = new Int8Array(8);
let best = 0, bestMoves = null, nodes = 0, limit = 0, stop = false, d1 = 0, view = 0, orig = null;
const name = (m) => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3];
function h1(tw, fl, sl) { const c = (sl / 24) | 0; return Math.max(TS[tw * 495 + c], FS[fl * 495 + c], TF[tw * 2048 + fl]); }
function s1(tw, fl, sl, cp, ue, de, k, lf) {
  const left = d1 - k - 1;
  for (let f = 0; f < 6; f++) {
    if (f === lf || f === lf - 3) continue;
    for (let p = 0; p < 3; p++) {
      const m = f * 3 + p;
      const tw2 = TW[tw * 18 + m], sl2 = SL[sl * 18 + m], c = (sl2 / 24) | 0;
      if (TS[tw2 * 495 + c] > left) continue;
      const fl2 = FL[fl * 18 + m];
      if (FS[fl2 * 495 + c] > left || TF[tw2 * 2048 + fl2] > left) continue;
      if (++nodes > limit && bestMoves) { stop = true; return; }
      path[k] = m;
      if (left === 0) {
        if (p === 1 || f === 0 || f === 3) continue; // a phase-2 move ends no new phase 1
        leaf(CP[cp * 18 + m], UE[ue * 18 + m], DE[de * 18 + m], sl2, f);
      } else s1(tw2, fl2, sl2, CP[cp * 18 + m], UE[ue * 18 + m], DE[de * 18 + m], k + 1, f);
      if (stop) return;
    }
  }
}
function leaf(cp, ue, de, sp, lf) {
  let h = CS[cp * 24 + sp];
  if (d1 + h >= best) return;
  tmp.fill(0);
  for (let e = 0; e < 4; e++) { tmp[(PKU[ue] >> (4 * e)) & 15] = e; tmp[(PKD[de] >> (4 * e)) & 15] = e + 4; }
  let ep = 0;
  for (let i = 0; i < 8; i++) { let c = 0; for (let j = i + 1; j < 8; j++) if (tmp[j] < tmp[i]) c++; ep = ep * (8 - i) + c; }
  h = Math.max(h, ES[ep * 24 + sp]);
  for (let d2 = h; d1 + d2 < best; d2++) {
    if (s2(cp, ep, sp, 0, d2, lf)) { found(d2); return; }
    if (stop) return;
  }
  if (nodes > limit && bestMoves) stop = true;
}
function s2(cp, ep, sp, k, d2, lf) {
  if (k === d2) return cp === 0 && ep === 0 && sp === 0;
  const left = d2 - k - 1;
  for (let i = 0; i < 10; i++) {
    const m = P2[i], f = (m / 3) | 0;
    if (f === lf || f === lf - 3) continue;
    const cp2 = CP[cp * 18 + m], sp2 = SL[sp * 18 + m];
    if (CS[cp2 * 24 + sp2] > left) continue;
    const ep2 = EP[ep * 18 + m];
    if (ES[ep2 * 24 + sp2] > left) continue;
    nodes++;
    path2[k] = m;
    if (s2(cp2, ep2, sp2, k + 1, d2, f)) return true;
  }
  return false;
}
function found(d2) {
  let mv = [...path.slice(0, d1), ...path2.slice(0, d2)];
  if (view & 1) mv = mv.reverse().map((m) => m - (m % 3) + 2 - (m % 3));
  for (let r = view >> 1; r > 0; r--) mv = mv.map((m) => SIGI[(m / 3) | 0] * 3 + (m % 3));
  let x = orig;
  for (const m of mv) x = mul(x, MV[m]);
  if (!isId(x)) return; // never accept an answer that does not solve the cube
  best = mv.length;
  bestMoves = mv;
}
function solve(s, budget) {
  orig = parse(s);
  const views = [];
  let t = s;
  for (let r = 0; r < 3; r++) {
    const x = parse(t);
    for (const y of [x, inv(x)]) views.push([twist(y), flip(y), four(8)(y), cperm(y), four(0)(y), four(4)(y)]);
    t = rotFacelets(t);
  }
  best = 99; bestMoves = null; nodes = 0; limit = budget; stop = false;
  for (d1 = 0; d1 < best && !stop; d1++) {
    for (view = 0; view < 6 && !stop; view++) {
      const [tw, fl, sl, cp, ue, de] = views[view];
      const h = h1(tw, fl, sl);
      if (h > d1) continue;
      if (d1 === 0) leaf(cp, ue, de, sl, -1);
      else s1(tw, fl, sl, cp, ue, de, 0, -1);
      if (best <= 14) stop = true; // at or under every par: full points
    }
  }
  return { moves: bestMoves, nodes };
}

const ids = readdirSync(IN).sort();
let used = 0;
for (let i = 0; i < ids.length; i++) {
  const s = [...readFileSync(`${IN}/${ids[i]}/cube.txt`, 'utf8').trim()].map((ch) => 'URFDLB'.indexOf(ch));
  const r = solve(s, (TOTAL - used) / (ids.length - i));
  used += r.nodes;
  mkdirSync(`${OUT}/${ids[i]}`, { recursive: true });
  writeFileSync(`${OUT}/${ids[i]}/solution.txt`, r.moves.map(name).join(' ') + '\n');
}
