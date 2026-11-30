// Rubik's cube solver v0: multi-view two-phase search (3 axes x cube/inverse), exact phase-1 pruning table
// (16-symmetry reduced, built to depth D1), phase-2 pruning tables, descending target length, node-budgeted.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const D1 = 8, BUDGET = Number(process.env.RB_BUDGET ?? 3e6);
type Cb = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const BASIC: Cb[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const solved = (): Cb => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });
function mul(a: Cb, b: Cb): Cb { // Kociemba's product, with mirrored corner orientations (3..5)
  const r: Cb = { cp: [], co: [], ep: [], eo: [] };
  for (let i = 0; i < 8; i++) {
    r.cp[i] = a.cp[b.cp[i]]; const x = a.co[b.cp[i]], y = b.co[i]; let o;
    if (x < 3 && y < 3) o = (x + y) % 3; else if (x < 3) { o = x + y; if (o >= 6) o -= 3; } else if (y < 3) { o = x - y; if (o < 3) o += 3; } else { o = x - y; if (o < 0) o += 3; }
    r.co[i] = o;
  }
  for (let i = 0; i < 12; i++) { r.ep[i] = a.ep[b.ep[i]]; r.eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return r;
}
function inv(a: Cb): Cb {
  const r: Cb = { cp: [], co: [], ep: [], eo: [] };
  for (let i = 0; i < 8; i++) r.cp[a.cp[i]] = i;
  for (let i = 0; i < 8; i++) { const o = a.co[r.cp[i]]; r.co[i] = o >= 3 ? o : (3 - o) % 3; }
  for (let i = 0; i < 12; i++) r.ep[a.ep[i]] = i;
  for (let i = 0; i < 12; i++) r.eo[i] = a.eo[r.ep[i]];
  return r;
}
const key = (c: Cb) => c.cp.join() + c.co.join() + c.ep.join() + c.eo.join();
const MOVES: Cb[] = [];
for (let f = 0; f < 6; f++) { let c = solved(); for (let p = 0; p < 3; p++) { c = mul(c, BASIC[f]); MOVES.push(c); } }
const SOLVED = key(solved());
// coordinates
const twistOf = (c: Cb) => { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; };
const flipOf = (c: Cb) => { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c.eo[i]; return t; };
const BIN: number[][] = []; for (let n = 0; n < 13; n++) { BIN[n] = []; for (let k = 0; k < 13; k++) BIN[n][k] = k === 0 ? 1 : n === 0 ? 0 : BIN[n - 1][k - 1] + (k <= n - 1 ? BIN[n - 1][k] : 0); }
const sliceOf = (c: Cb) => { let s = 0, x = 1; for (let i = 11; i >= 0; i--) if (c.ep[i] >= 8) { s += BIN[11 - i][x]; x++; } return s; };
const permOf = (a: number[], n: number, off: number) => { let r = 0; for (let i = n - 1; i > 0; i--) { let k = 0; for (let j = i - 1; j >= 0; j--) if (a[off + j] > a[off + i]) k++; r = (r + k) * i; } return r; };
const setTwist = (t: number) => { const c = solved(); let s = 0; for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; s += c.co[i]; t = (t / 3) | 0; } c.co[7] = (15 - s) % 3; return c; };
const setFlip = (t: number) => { const c = solved(); let s = 0; for (let i = 10; i >= 0; i--) { c.eo[i] = t & 1; s += t & 1; t >>= 1; } c.eo[11] = s & 1; return c; };
function moveTable(coordOf: (c: Cb) => number, n: number, moves: number[]): Int32Array { // BFS over representatives
  const k = moves.length, T = new Int32Array(n * k), seen = new Uint8Array(n), c0 = solved(), q = [c0]; seen[coordOf(c0)] = 1;
  for (let h = 0; h < q.length; h++) { const c = q[h], x = coordOf(c); for (let i = 0; i < k; i++) { const d = mul(c, MOVES[moves[i]]), y = coordOf(d); T[x * k + i] = y; if (!seen[y]) { seen[y] = 1; q.push(d); } } }
  return T;
}
const ALL = [...Array(18).keys()];
const TW = moveTable(twistOf, 2187, ALL), FL = moveTable(flipOf, 2048, ALL), SL = moveTable(sliceOf, 495, ALL);
// symmetries
const S_F2: Cb = { cp: [5, 4, 7, 6, 1, 0, 3, 2], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const S_U4: Cb = { cp: [3, 0, 1, 2, 7, 4, 5, 6], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] };
const S_LR2: Cb = { cp: [1, 0, 3, 2, 5, 4, 7, 6], co: [3, 3, 3, 3, 3, 3, 3, 3], ep: [2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const SURF3: Cb = { cp: [0, 4, 5, 1, 3, 7, 6, 2], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], eo: [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] };
const SYM: Cb[] = [];
{ let c = solved(); for (let f2 = 0; f2 < 2; f2++) { for (let u4 = 0; u4 < 4; u4++) { for (let lr = 0; lr < 2; lr++) { SYM.push(c); c = mul(c, S_LR2); } c = mul(c, S_U4); } c = mul(c, S_F2); } }
const SI = SYM.map(inv), SKEY = SYM.map(key);
const INVS = SI.map((s) => SKEY.indexOf(key(s)));
// phase-1 table, sym-reduced over flipslice
const sliceRep: number[][] = [];
for (let mask = 0; mask < 4096; mask++) { let pc = 0; for (let i = 0; i < 12; i++) pc += mask >> i & 1; if (pc !== 4) continue; const c = solved(); let a = 8, b = 0; for (let i = 0; i < 12; i++) c.ep[i] = mask >> i & 1 ? a++ : b++; sliceRep[sliceOf(c)] = c.ep; }
const NFS = 495 * 2048, CLS = new Int32Array(NFS).fill(-1), SYMI = new Uint8Array(NFS), REP: number[] = [], STAB: number[][] = [];
for (let fs = 0; fs < NFS; fs++) {
  if (CLS[fs] >= 0) continue;
  const cls = REP.length; REP.push(fs); const c = solved(); c.ep = sliceRep[(fs / 2048) | 0].slice(); c.eo = setFlip(fs % 2048).eo; const st: number[] = [];
  for (let s = 0; s < 16; s++) { const d = mul(mul(SI[s], c), SYM[s]); const y = sliceOf(d) * 2048 + flipOf(d); if (CLS[y] < 0) { CLS[y] = cls; SYMI[y] = INVS[s]; } if (y === fs) st.push(s); }
  STAB.push(st);
}
const TC = new Uint16Array(2187 * 16);
for (let t = 0; t < 2187; t++) { const c = setTwist(t); for (let s = 0; s < 16; s++) TC[t * 16 + s] = twistOf(mul(mul(SI[s], c), SYM[s])); }
const NC = REP.length, P1 = new Uint8Array(NC * 2187).fill(255);
const setE = (cls: number, t: number, d: number) => { const i = cls * 2187 + t; if (P1[i] !== 255) return; P1[i] = d; for (const s of STAB[cls]) { const j = cls * 2187 + TC[t * 16 + s]; if (P1[j] === 255) P1[j] = d; } };
setE(0, 0, 0);
for (let d = 0; d < D1; d++) for (let i = 0; i < P1.length; i++) if (P1[i] === d) {
  const cls = (i / 2187) | 0, t = i - cls * 2187, fs = REP[cls], fl = fs % 2048, sl = (fs / 2048) | 0;
  for (let m = 0; m < 18; m++) { const y = SL[sl * 18 + m] * 2048 + FL[fl * 18 + m]; setE(CLS[y], TC[TW[t * 18 + m] * 16 + SYMI[y]], d + 1); }
}
for (let i = 0; i < P1.length; i++) if (P1[i] === 255) P1[i] = D1 + 1;
const p1 = (t: number, f: number, s: number) => { const y = s * 2048 + f; return P1[CLS[y] * 2187 + TC[t * 16 + SYMI[y]]]; };
// phase 2
const P2M = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const cpOf = (c: Cb) => permOf(c.cp, 8, 0), udOf = (c: Cb) => permOf(c.ep, 8, 0), spOf = (c: Cb) => permOf(c.ep.map((x) => x - 8), 4, 8);
const CP2 = moveTable(cpOf, 40320, P2M), UD2 = moveTable(udOf, 40320, P2M), SP2 = moveTable(spOf, 24, P2M);
function pdb2(M1: Int32Array): Uint8Array {
  const N = 40320 * 24, D = new Uint8Array(N).fill(255); D[0] = 0;
  for (let d = 0, done = 1; done < N; d++) { let c = 0; for (let i = 0; i < N; i++) if (D[i] === d) { const a = (i / 24) | 0, b = i % 24; for (let m = 0; m < 10; m++) { const j = M1[a * 10 + m] * 24 + SP2[b * 10 + m]; if (D[j] === 255) { D[j] = d + 1; c++; } } } done += c; if (!c) break; }
  return D;
}
const PC = pdb2(CP2), PU = pdb2(UD2);
// views
const SURF3I = inv(SURF3);
const MKEY = MOVES.map(key);
const conjM = ALL.map((m) => MKEY.indexOf(key(mul(mul(SURF3I, MOVES[m]), SURF3))));
const unconj = ALL.map((m) => conjM.indexOf(m));
const invMove = (m: number) => m - (m % 3) + 2 - (m % 3);
const isG1 = (m: number) => { const f = (m / 3) | 0; return f === 0 || f === 3 || m % 3 === 1; };
const apply = (c: Cb, ms: number[]) => { for (const m of ms) c = mul(c, MOVES[m]); return c; };
function solve(cube: Cb): number[] {
  type V = { c: Cb; ax: number; inv: number; t: number; f: number; s: number };
  const views: V[] = [];
  for (let iv = 0; iv < 2; iv++) { let c = iv ? inv(cube) : cube; for (let ax = 0; ax < 3; ax++) { views.push({ c, ax, inv: iv, t: twistOf(c), f: flipOf(c), s: sliceOf(c) }); c = mul(mul(SURF3I, c), SURF3); } }
  let nodes = 0, best: number[] | null = null; const path: number[] = [], p2: number[] = [];
  const toOrig = (vw: V, seq: number[]) => { let s = seq.map((v) => { for (let i = 0; i < vw.ax; i++) v = unconj[v]; return v; }); if (vw.inv) s = s.reverse().map(invMove); return s; };
  function phase2(cp: number, ud: number, sp: number, g: number, bound: number, last: number): boolean {
    nodes++;
    const a = PC[cp * 24 + sp], b = PU[ud * 24 + sp];
    if ((a > b ? a : b) > bound - g) return false;
    if (cp === 0 && ud === 0 && sp === 0) return true;
    if (g === bound) return false;
    for (let i = 0; i < 10; i++) { const m = P2M[i], fc = (m / 3) | 0; if (fc === last || fc === last - 3) continue; p2.push(m); if (phase2(CP2[cp * 10 + i], UD2[ud * 10 + i], SP2[sp * 10 + i], g + 1, bound, fc)) return true; p2.pop(); }
    return false;
  }
  function phase1(vw: V, t: number, f: number, s: number, g: number, l1: number, T: number, last: number): boolean {
    nodes++;
    if (g + p1(t, f, s) > l1) return false;
    if (g === l1) {
      if (l1 > 0 && isG1(path[l1 - 1])) return false;
      const cc = apply(vw.c, path), cp = cpOf(cc), ud = udOf(cc), sp = spOf(cc);
      for (let b = 0; b <= T - l1; b++) { p2.length = 0; if (phase2(cp, ud, sp, 0, b, l1 ? (path[l1 - 1] / 3) | 0 : -9)) { best = toOrig(vw, path.concat(p2)); return true; } }
      return false;
    }
    if (nodes > BUDGET) return false;
    for (let m = 0; m < 18; m++) { const fc = (m / 3) | 0; if (fc === last || fc === last - 3) continue; path.push(m); if (phase1(vw, TW[t * 18 + m], FL[f * 18 + m], SL[s * 18 + m], g + 1, l1, T, fc)) return true; path.pop(); }
    return false;
  }
  let T = 22;
  for (;;) {
    let ok = false;
    outer: for (let l1 = 0; l1 <= T; l1++) for (const vw of views) { path.length = 0; if (phase1(vw, vw.t, vw.f, vw.s, 0, l1, T, -9)) { ok = true; break outer; } if (nodes > BUDGET) break outer; }
    if (!ok || !best) break;
    T = best.length - 1;
    if (T < 0) break;
  }
  return best ?? [];
}
// facelets -> cubie
const FACES = 'URFDLB', fct = (fc: string, n: number) => 9 * FACES.indexOf(fc) + n - 1;
const CF = [['U', 9, 'R', 1, 'F', 3], ['U', 7, 'F', 1, 'L', 3], ['U', 1, 'L', 1, 'B', 3], ['U', 3, 'B', 1, 'R', 3], ['D', 3, 'F', 9, 'R', 7], ['D', 1, 'L', 9, 'F', 7], ['D', 7, 'B', 9, 'L', 7], ['D', 9, 'R', 9, 'B', 7]].map((a) => [fct(a[0] as string, a[1] as number), fct(a[2] as string, a[3] as number), fct(a[4] as string, a[5] as number)]);
const EF = [['U', 6, 'R', 2], ['U', 8, 'F', 2], ['U', 4, 'L', 2], ['U', 2, 'B', 2], ['D', 6, 'R', 8], ['D', 2, 'F', 8], ['D', 4, 'L', 8], ['D', 8, 'B', 8], ['F', 6, 'R', 4], ['F', 4, 'L', 6], ['B', 6, 'L', 4], ['B', 4, 'R', 6]].map((a) => [fct(a[0] as string, a[1] as number), fct(a[2] as string, a[3] as number)]);
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'], EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s: string): Cb {
  const c = solved();
  for (let i = 0; i < 8; i++) { let o = 0; while (s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++; c.cp[i] = CC.indexOf(s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]]); c.co[i] = o; }
  for (let i = 0; i < 12; i++) { const a = s[EF[i][0]], b = s[EF[i][1]]; let j = EC.indexOf(a + b), o = 0; if (j < 0) { j = EC.indexOf(b + a); o = 1; } c.ep[i] = j; c.eo[i] = o; }
  return c;
}
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(`${I}/${id}/cube.txt`, 'utf8').trim());
  const sol = solve(cube);
  mkdirSync(`${O}/${id}`, { recursive: true });
  writeFileSync(`${O}/${id}/solution.txt`, sol.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ') + '\n');
  if (process.env.RB_LOG) console.error(id, sol.length, key(apply(cube, sol)) === SOLVED ? 'ok' : 'BAD');
}
