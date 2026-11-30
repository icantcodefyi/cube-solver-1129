// Rubik's cube solver v1: G1-sandwich search (solution = A . M . B, M a run of <U,D,R2,L2,F2,B2> moves of one axis,
// prefix A cached per view), exact phase-1 pruning table (16-symmetry reduced, depth <= 9 exact), phase-2 tables,
// descending target length, all work budgeted by node counts (deterministic).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const AMAX = 5, PD = 8, LOG = false;
const t00 = Date.now();
const lg = (...a: unknown[]) => { if (LOG) console.error(((Date.now() - t00) / 1000).toFixed(2), ...a); };
type Cb = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const solved = (): Cb => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });
const z8 = [0, 0, 0, 0, 0, 0, 0, 0], z12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
const BASIC: Cb[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: z8, ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: z12 },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: z12 },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: z8, ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: z12 },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: z12 },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
function mul(a: Cb, b: Cb): Cb { // Kociemba's product; corner orientations 3..5 mark mirrored cubes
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
const key = (c: Cb) => c.cp.join() + '|' + c.co.join() + '|' + c.ep.join() + '|' + c.eo.join();
const MOVES: Cb[] = [];
for (let f = 0; f < 6; f++) { let c = solved(); for (let p = 0; p < 3; p++) { c = mul(c, BASIC[f]); MOVES.push(c); } }
const MCP = new Int8Array(144), MCO = new Int8Array(144), MEP = new Int8Array(216), MEO = new Int8Array(216);
for (let m = 0; m < 18; m++) { const M = MOVES[m]; for (let i = 0; i < 8; i++) { MCP[m * 8 + i] = M.cp[i]; MCO[m * 8 + i] = M.co[i]; } for (let i = 0; i < 12; i++) { MEP[m * 12 + i] = M.ep[i]; MEO[m * 12 + i] = M.eo[i]; } }
// ---- coordinates: twist 2187, flip 2048, slice (positions of edges 8..11) 495 via bitmask ----
const MASK2SL = new Int16Array(4096).fill(-1), SL2MASK = new Int16Array(495);
{ let n = 0; for (let mask = 0; mask < 4096; mask++) { let pc = 0; for (let i = 0; i < 12; i++) pc += (mask >> i) & 1; if (pc === 4) { MASK2SL[mask] = n; SL2MASK[n++] = mask; } } }
const twistOf = (c: Cb) => { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; };
const fsOf = (c: Cb) => { let f = 0, mk = 0; for (let i = 0; i < 12; i++) { if (i < 11) f = f * 2 + c.eo[i]; if (c.ep[i] >= 8) mk |= 1 << i; } return MASK2SL[mk] * 2048 + f; };
const TW = new Uint16Array(2187 * 18), FL = new Uint16Array(2048 * 18), SLM = new Uint16Array(495 * 18);
{ const co = new Int8Array(8), eo = new Int8Array(12);
  for (let t = 0; t < 2187; t++) { let x = t, s = 0; for (let i = 6; i >= 0; i--) { co[i] = x % 3; s += co[i]; x = (x / 3) | 0; } co[7] = (15 - s) % 3;
    for (let m = 0; m < 18; m++) { let r = 0; for (let i = 0; i < 7; i++) r = r * 3 + (co[MCP[m * 8 + i]] + MCO[m * 8 + i]) % 3; TW[t * 18 + m] = r; } }
  for (let f = 0; f < 2048; f++) { let x = f, p = 0; for (let i = 10; i >= 0; i--) { eo[i] = x & 1; p ^= x & 1; x >>= 1; } eo[11] = p;
    for (let m = 0; m < 18; m++) { let r = 0; for (let i = 0; i < 11; i++) r = r * 2 + (eo[MEP[m * 12 + i]] ^ MEO[m * 12 + i]); FL[f * 18 + m] = r; } }
  for (let s = 0; s < 495; s++) { const mk = SL2MASK[s]; for (let m = 0; m < 18; m++) { let r = 0; for (let i = 0; i < 12; i++) if ((mk >> MEP[m * 12 + i]) & 1) r |= 1 << i; SLM[s * 18 + m] = MASK2SL[r]; } } }
// ---- symmetries (16, preserving the UD axis) ----
const S_F2: Cb = { cp: [5, 4, 7, 6, 1, 0, 3, 2], co: z8, ep: [6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10], eo: z12 };
const S_U4: Cb = { cp: [3, 0, 1, 2, 7, 4, 5, 6], co: z8, ep: [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] };
const S_LR2: Cb = { cp: [1, 0, 3, 2, 5, 4, 7, 6], co: [3, 3, 3, 3, 3, 3, 3, 3], ep: [2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10], eo: z12 };
const SURF3: Cb = { cp: [0, 4, 5, 1, 3, 7, 6, 2], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], eo: [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] };
const SYM: Cb[] = [];
{ let c = solved(); for (let f2 = 0; f2 < 2; f2++) { for (let u4 = 0; u4 < 4; u4++) { for (let lr = 0; lr < 2; lr++) { SYM.push(c); c = mul(c, S_LR2); } c = mul(c, S_U4); } c = mul(c, S_F2); } }
const SI = SYM.map(inv), SKEY = SYM.map(key), INVS = SI.map((s) => SKEY.indexOf(key(s)));
// flipslice classes: CS[fs] = cls*16 + sym such that rep = conj_sym(fs)
const NFS = 495 * 2048, CS = new Int32Array(NFS).fill(-1), REP = new Int32Array(64430), STAB: (number[] | null)[] = [];
let NC = 0;
{ const ep = new Int8Array(12), eo = new Int8Array(12);
  for (let fs = 0; fs < NFS; fs++) {
    if (CS[fs] >= 0) continue;
    const cls = NC++; REP[cls] = fs;
    const mk0 = SL2MASK[(fs / 2048) | 0]; let x = fs % 2048, p = 0; for (let i = 10; i >= 0; i--) { eo[i] = x & 1; p ^= x & 1; x >>= 1; } eo[11] = p;
    let a = 8, b = 0; for (let i = 0; i < 12; i++) ep[i] = (mk0 >> i) & 1 ? a++ : b++;
    const st: number[] = [];
    for (let k = 0; k < 16; k++) { const S = SYM[k], Si = SI[k]; let r = 0, mk = 0;
      for (let i = 0; i < 12; i++) { const q = S.ep[i], e = ep[q]; const o = (Si.eo[e] + eo[q] + S.eo[i]) & 1; if (i < 11) r = r * 2 + o; if (Si.ep[e] >= 8) mk |= 1 << i; }
      const y = MASK2SL[mk] * 2048 + r; if (CS[y] < 0) CS[y] = cls * 16 + INVS[k]; if (y === fs) st.push(k); }
    STAB.push(st.length > 1 ? st : null);
  } }
const TC = new Uint16Array(2187 * 16);
for (let t = 0; t < 2187; t++) { const c = solved(); let x = t, s = 0; for (let i = 6; i >= 0; i--) { c.co[i] = x % 3; s += c.co[i]; x = (x / 3) | 0; } c.co[7] = (15 - s) % 3; for (let k = 0; k < 16; k++) TC[t * 16 + k] = twistOf(mul(mul(SI[k], c), SYM[k])); }
lg('classes', NC);
// ---- phase-1 table P[cls*2187 + twist], exact to depth 9, 10 beyond ----
const NE = NC * 2187, P = new Uint8Array(NE).fill(15);
{ const CM = new Int32Array(NC * 18);
  for (let c = 0; c < NC; c++) { const fs = REP[c], f = fs % 2048, s = (fs / 2048) | 0; for (let m = 0; m < 18; m++) CM[c * 18 + m] = CS[SLM[s * 18 + m] * 2048 + FL[f * 18 + m]]; }
  const cs0 = CS[MASK2SL[0xf00] * 2048], i0 = (cs0 >> 4) * 2187; P[i0] = 0;
  let front = new Int32Array(1); front[0] = i0; let fn = 1; let buf = new Int32Array(9e6);
  for (let d = 0; d < PD; d++) {
    const last = d === PD - 1; let nn = 0;
    for (let q = 0; q < fn; q++) { const i = front[q], cls = (i / 2187) | 0, t = i - cls * 2187, cb = cls * 18, tb = t * 18;
      for (let m = 0; m < 18; m++) { const cs = CM[cb + m], c2 = cs >> 4, t2 = TC[TW[tb + m] * 16 + (cs & 15)], j = c2 * 2187 + t2;
        if (P[j] !== 15) continue; P[j] = d + 1; if (!last) buf[nn++] = j;
        const st = STAB[c2]; if (st) for (const s of st) { const jj = c2 * 2187 + TC[t2 * 16 + s]; if (P[jj] === 15) { P[jj] = d + 1; if (!last) buf[nn++] = jj; } } } }
    const tmp = front; front = buf; buf = d === 0 ? new Int32Array(9e6) : tmp; fn = nn; lg('p1 depth', d + 1, nn);
  }
  for (let i = 0; i < NE; i++) if (P[i] === 15) P[i] = PD + 1; }
const h1 = (t: number, fs: number) => { const cs = CS[fs]; return P[(cs >> 4) * 2187 + TC[t * 16 + (cs & 15)]]; };
lg('p1 done');
// ---- axis conjugation by S_URF3 ----
const SURF3I = inv(SURF3), MKEY = MOVES.map(key);
const conjM = [...Array(18).keys()].map((m) => MKEY.indexOf(key(mul(mul(SURF3I, MOVES[m]), SURF3))));
const M1 = Int8Array.from(conjM), M2 = Int8Array.from(conjM.map((m) => conjM[m]));
const U1 = conjM.map((_, v) => conjM.indexOf(v)), UNC = [[...Array(18).keys()], U1, U1.map((v) => U1[v])];
const cj = (c: Cb) => mul(mul(SURF3I, c), SURF3);
const SCPa = Int8Array.from(SURF3.cp), SCOa = Int8Array.from(SURF3.co), SEPa = Int8Array.from(SURF3.ep), SEOa = Int8Array.from(SURF3.eo);
const RCPa = Int8Array.from(SURF3I.cp), RCOa = Int8Array.from(SURF3I.co), REPa = Int8Array.from(SURF3I.ep), REOa = Int8Array.from(SURF3I.eo);
// ---- phase 2: cperm 40320, UD-edge perm 40320, slice perm 24 under <U,D,R2,L2,F2,B2> ----
const permOf = (a: ArrayLike<number>, n: number, off: number, sub: number) => { let r = 0; for (let i = n - 1; i > 0; i--) { let k = 0; for (let j = i - 1; j >= 0; j--) if (a[off + j] > a[off + i]) k++; r = (r + k) * i; } return r; };
const unperm = (x: number, n: number) => { const a: number[] = [], used: boolean[] = []; const ks: number[] = [];
  for (let i = 1; i < n; i++) { ks[i] = x % (i + 1); x = Math.floor(x / (i + 1)); }
  // inverse of permOf: build from the end
  const res = new Array(n); const avail = [...Array(n).keys()];
  for (let i = n - 1; i >= 0; i--) { const k = i ? ks[i] : 0; // k = count of j<i with a[j] > a[i]  => a[i] is the (i-k)th smallest of remaining among first i+1
    const idx = i - k; res[i] = avail[idx]; avail.splice(idx, 1); }
  void a; void used; return res; };
const P2M = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const CPM = new Uint16Array(40320 * 18), CP2 = new Uint16Array(40320 * 10), UD2 = new Uint16Array(40320 * 10), SP2 = new Uint8Array(24 * 10), INV8 = new Uint16Array(40320);
{ for (let x = 0; x < 40320; x++) { const p = unperm(x, 8), q: number[] = [];
    for (let i = 0; i < 8; i++) q[p[i]] = i; INV8[x] = permOf(q, 8, 0, 0);
    const t = new Array(8);
    for (let m = 0; m < 18; m++) { for (let i = 0; i < 8; i++) t[i] = p[MCP[m * 8 + i]]; CPM[x * 18 + m] = permOf(t, 8, 0, 0); }
    for (let k = 0; k < 10; k++) { const m = P2M[k]; for (let i = 0; i < 8; i++) t[i] = p[MCP[m * 8 + i]]; CP2[x * 10 + k] = permOf(t, 8, 0, 0); for (let i = 0; i < 8; i++) t[i] = p[MEP[m * 12 + i]]; UD2[x * 10 + k] = permOf(t, 8, 0, 0); } }
  for (let x = 0; x < 24; x++) { const p = unperm(x, 4), t = new Array(4); for (let k = 0; k < 10; k++) { const m = P2M[k]; for (let i = 0; i < 4; i++) t[i] = p[MEP[m * 12 + 8 + i] - 8]; SP2[x * 10 + k] = permOf(t, 4, 0, 0); } } }
function pdb2(M: Uint16Array): Uint8Array {
  const N = 40320 * 24, D = new Uint8Array(N).fill(255); D[0] = 0;
  for (let d = 0, done = 1; done < N; d++) { let c = 0; for (let i = 0; i < N; i++) if (D[i] === d) { const a = (i / 24) | 0, b = i % 24; for (let m = 0; m < 10; m++) { const j = M[a * 10 + m] * 24 + SP2[b * 10 + m]; if (D[j] === 255) { D[j] = d + 1; c++; } } } done += c; if (!c) break; }
  return D;
}
const PC = pdb2(CP2), PU = pdb2(UD2);
const PCMIN = new Uint8Array(40320).fill(99); for (let i = 0; i < PC.length; i++) { const a = (i / 24) | 0; if (PC[i] < PCMIN[a]) PCMIN[a] = PC[i]; }
const ISG1 = new Uint8Array(18); for (let m = 0; m < 18; m++) { const f = (m / 3) | 0; ISG1[m] = f === 0 || f === 3 || m % 3 === 1 ? 1 : 0; }
const invMove = (m: number) => m - (m % 3) + 2 - (m % 3);
lg('tables done');
// ---------------- solver ----------------
type Fr = { c: Cb; v: number; ax: number };
// scratch for prefix caches (shared): level d holds at most 18*15^(d-1) prefixes
const OFF = [0, 1, 19, 289, 4339, 65089, 976339]; const SPK = new Int32Array(OFF[6]), SH = new Uint8Array(OFF[6]), SHF = new Uint8Array(OFF[6]);
function makeSolver(cube: Cb) {
  let nodes = 0, budget = 0, best: number[] | null = null;
  const frames: Fr[] = [];
  for (let v = 0; v < 2; v++) { let c = v ? inv(cube) : cube; for (let ax = 0; ax < 3; ax++) { frames.push({ c, v, ax }); c = cj(c); } }
  const SCP = new Int8Array(16 * 8), SCO = new Int8Array(16 * 8), SEP = new Int8Array(16 * 12), SEO = new Int8Array(16 * 12), ST = new Int32Array(16 * 6);
  const A = new Int8Array(32), Q = new Int8Array(32), p2: number[] = [];
  const YCP = new Int8Array(8), YCO = new Int8Array(8), YEP = new Int8Array(12), YEO = new Int8Array(12);
  const Y1 = { cp: new Int8Array(8), co: new Int8Array(8), ep: new Int8Array(12), eo: new Int8Array(12), t: 0, fs: 0 }, Y2 = { cp: new Int8Array(8), co: new Int8Array(8), ep: new Int8Array(12), eo: new Int8Array(12), t: 0, fs: 0 };
  const WCP = new Int8Array(8), WCO = new Int8Array(8), WEP = new Int8Array(12), WEO = new Int8Array(12), t8 = new Int8Array(8), t8b = new Int8Array(8), t12 = new Int8Array(12), t12b = new Int8Array(12);
  let T = 0, k = 0, a = 0, b = 0, fr: Fr = frames[0];
  function conjArr(cp: Int8Array, co: Int8Array, ep: Int8Array, eo: Int8Array, o: typeof Y1) {
    let t = 0;
    for (let i = 0; i < 8; i++) { const p = SCPa[i], q = cp[p]; o.cp[i] = RCPa[q]; const x = (RCOa[q] + co[p] + SCOa[i]) % 3; o.co[i] = x; if (i < 7) t = t * 3 + x; }
    let fl = 0, mk = 0;
    for (let i = 0; i < 12; i++) { const p = SEPa[i], q = ep[p], e = REPa[q]; o.ep[i] = e; const x = REOa[q] ^ eo[p] ^ SEOa[i]; o.eo[i] = x; if (i < 11) fl = fl * 2 + x; if (e >= 8) mk |= 1 << i; }
    o.t = t; o.fs = MASK2SL[mk] * 2048 + fl;
  }
  function phase2(cp: number, ud: number, sp: number, g: number, bound: number, last: number): boolean {
    nodes++;
    const x = PC[cp * 24 + sp], y = PU[ud * 24 + sp];
    if ((x > y ? x : y) > bound - g) return false;
    if (g === bound) return true;
    for (let i = 0; i < 10; i++) { const m = P2M[i], fc = (m / 3) | 0; if (fc === last || fc === last - 3) continue; p2.push(m); if (phase2(CP2[cp * 10 + i], UD2[ud * 10 + i], SP2[sp * 10 + i], g + 1, bound, fc)) return true; p2.pop(); }
    return false;
  }
  function leafG1(): boolean { // W = Y.Q is in G1; Z = W^-1 = B.X.A must be finished by a phase-2 M within T-k
    WCP.set(YCP); WCO.set(YCO); WEP.set(YEP); WEO.set(YEO);
    for (let j = 0; j < b; j++) { const m = Q[j];
      for (let i = 0; i < 8; i++) { const p = MCP[m * 8 + i]; t8[i] = WCP[p]; t8b[i] = (WCO[p] + MCO[m * 8 + i]) % 3; } WCP.set(t8); WCO.set(t8b);
      for (let i = 0; i < 12; i++) { const p = MEP[m * 12 + i]; t12[i] = WEP[p]; t12b[i] = WEO[p] ^ MEO[m * 12 + i]; } WEP.set(t12); WEO.set(t12b); }
    for (let i = 0; i < 8; i++) t8[WCP[i]] = i; for (let i = 0; i < 12; i++) t12[WEP[i]] = i;
    const cp = permOf(t8, 8, 0, 0), ud = permOf(t12, 8, 0, 0); for (let i = 0; i < 4; i++) t8b[i] = t12[8 + i] - 8; const sp = permOf(t8b, 4, 0, 0);
    const rest = T - k, x = PC[cp * 24 + sp], y = PU[ud * 24 + sp], lb = x > y ? x : y; if (lb > rest) return false;
    const lastA = a ? (A[a - 1] / 3) | 0 : -9;
    for (let bb = lb; bb <= rest; bb++) { p2.length = 0; if (phase2(cp, ud, sp, 0, bb, lastA)) {
      const sol: number[] = []; for (let i = 0; i < a; i++) sol.push(A[i]); for (const m of p2) sol.push(m); for (let i = b - 1; i >= 0; i--) sol.push(invMove(Q[i]));
      let o = sol.map((v) => UNC[fr.ax][v]); if (fr.v) o = o.reverse().map(invMove);
      best = o; return true; } }
    return false;
  }
  function inner(t0: number, f0: number, s0: number, t1: number, f1: number, s1: number, t2: number, f2: number, s2: number, cp: number, g: number, last: number): boolean {
    const r = T - a - g - 1;
    for (let m = 0; m < 18; m++) {
      const fc = (m / 3) | 0; if (fc === last || fc === last - 3) continue;
      if (g + 1 === b && ISG1[m]) continue;
      const nt = TW[t0 * 18 + m], nf = FL[f0 * 18 + m], ns = SLM[s0 * 18 + m]; let cs = CS[ns * 2048 + nf];
      if (g + 1 + P[(cs >> 4) * 2187 + TC[nt * 16 + (cs & 15)]] > b) continue;
      nodes++;
      const x = M1[m], at = TW[t1 * 18 + x], af = FL[f1 * 18 + x], as = SLM[s1 * 18 + x]; cs = CS[as * 2048 + af]; if (P[(cs >> 4) * 2187 + TC[at * 16 + (cs & 15)]] > r) continue;
      const y = M2[m], bt = TW[t2 * 18 + y], bf = FL[f2 * 18 + y], bs = SLM[s2 * 18 + y]; cs = CS[bs * 2048 + bf]; if (P[(cs >> 4) * 2187 + TC[bt * 16 + (cs & 15)]] > r) continue;
      const ncp = CPM[cp * 18 + m];
      Q[g] = m;
      if (g + 1 === b) { if (PCMIN[INV8[ncp]] <= T - k && leafG1()) return true; }
      else if (inner(nt, nf, ns, at, af, as, bt, bf, bs, ncp, g + 1, fc)) return true;
      if (nodes > budget) return false;
    }
    return false;
  }
  function leaf(d: number): boolean { // XA (prefix of length d = a) on the stack; Y = (XA)^-1
    const o8 = d * 8, o12 = d * 12;
    for (let i = 0; i < 8; i++) { const j = SCP[o8 + i]; YCP[j] = i; YCO[j] = (3 - SCO[o8 + i]) % 3; }
    for (let i = 0; i < 12; i++) { const j = SEP[o12 + i]; YEP[j] = i; YEO[j] = SEO[o12 + i]; }
    let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + YCO[i];
    let fl = 0, mk = 0; for (let i = 0; i < 12; i++) { if (i < 11) fl = fl * 2 + YEO[i]; if (YEP[i] >= 8) mk |= 1 << i; }
    const sl = MASK2SL[mk];
    if (h1(t, sl * 2048 + fl) > b) return false;
    if (b === 0) return leafG1();
    const r = T - a;
    conjArr(YCP, YCO, YEP, YEO, Y1); if (h1(Y1.t, Y1.fs) > r) return false;
    conjArr(Y1.cp, Y1.co, Y1.ep, Y1.eo, Y2); if (h1(Y2.t, Y2.fs) > r) return false;
    return inner(t, fl, sl, Y1.t, Y1.fs % 2048, (Y1.fs / 2048) | 0, Y2.t, Y2.fs % 2048, (Y2.fs / 2048) | 0, permOf(YCP, 8, 0, 0), 0, -9);
  }
  // prefix caches per frame: packed moves sorted by h = P1((XA)^-1), with hf = max 3-axis P1 of XA
  const cache: { pk: Int32Array; hf: Uint8Array; end: Int32Array }[][] = [];
  function setRoot(c: Cb) {
    for (let i = 0; i < 8; i++) { SCP[i] = c.cp[i]; SCO[i] = c.co[i]; } for (let i = 0; i < 12; i++) { SEP[i] = c.ep[i]; SEO[i] = c.eo[i]; }
    const c1 = cj(c), c2 = cj(c1); ST[0] = twistOf(c); ST[1] = fsOf(c); ST[2] = twistOf(c1); ST[3] = fsOf(c1); ST[4] = twistOf(c2); ST[5] = fsOf(c2);
  }
  function push(d: number, m: number) {
    const o8 = d * 8, o12 = d * 12, n8 = o8 + 8, n12 = o12 + 12;
    for (let i = 0; i < 8; i++) { const p = MCP[m * 8 + i]; SCP[n8 + i] = SCP[o8 + p]; SCO[n8 + i] = (SCO[o8 + p] + MCO[m * 8 + i]) % 3; }
    for (let i = 0; i < 12; i++) { const p = MEP[m * 12 + i]; SEP[n12 + i] = SEP[o12 + p]; SEO[n12 + i] = SEO[o12 + p] ^ MEO[m * 12 + i]; }
  }
  function buildCache(fi: number) {
    const cnt0 = [0, 0, 0, 0, 0, 0, 0, 0];
    setRoot(frames[fi].c);
    const fsm = (fs: number, m: number) => SLM[((fs / 2048) | 0) * 18 + m] * 2048 + FL[(fs % 2048) * 18 + m];
    const rec = (d: number, last: number, code: number) => {
      nodes++;
      if (d === 0 || !ISG1[A[d - 1]]) { const o8 = d * 8, o12 = d * 12;
        let t = 0; for (let i = 0; i < 8; i++) { const j = SCP[o8 + i]; YCO[j] = (3 - SCO[o8 + i]) % 3; } for (let i = 0; i < 7; i++) t = t * 3 + YCO[i];
        for (let i = 0; i < 12; i++) { const j = SEP[o12 + i]; YEP[j] = i; YEO[j] = SEO[o12 + i]; }
        let fl = 0, mk = 0; for (let i = 0; i < 12; i++) { if (i < 11) fl = fl * 2 + YEO[i]; if (YEP[i] >= 8) mk |= 1 << i; }
        const s = d * 6; let f = h1(ST[s], ST[s + 1]), x = h1(ST[s + 2], ST[s + 3]); if (x > f) f = x; x = h1(ST[s + 4], ST[s + 5]); if (x > f) f = x;
        const o = OFF[d] + cnt0[d]++; SPK[o] = code; SH[o] = h1(t, MASK2SL[mk] * 2048 + fl); SHF[o] = f; }
      if (d === AMAX) return;
      const s = d * 6;
      for (let m = 0; m < 18; m++) {
        const fc = (m / 3) | 0; if (fc === last || fc === last - 3) continue;
        ST[s + 6] = TW[ST[s] * 18 + m]; ST[s + 7] = fsm(ST[s + 1], m);
        const x = M1[m]; ST[s + 8] = TW[ST[s + 2] * 18 + x]; ST[s + 9] = fsm(ST[s + 3], x);
        const y = M2[m]; ST[s + 10] = TW[ST[s + 4] * 18 + y]; ST[s + 11] = fsm(ST[s + 5], y);
        push(d, m); A[d] = m; rec(d + 1, fc, code * 18 + m);
      }
    };
    rec(0, -9, 0);
    const lists = [];
    for (let d = 0; d <= AMAX; d++) { const n = cnt0[d], o0 = OFF[d], cnt = new Int32Array(17), pk = new Int32Array(n), hf = new Uint8Array(n);
      for (let i = 0; i < n; i++) cnt[SH[o0 + i] + 1]++; for (let i = 1; i < 17; i++) cnt[i] += cnt[i - 1];
      const st = Int32Array.from(cnt); for (let i = 0; i < n; i++) { const w = st[SH[o0 + i]]++; pk[w] = SPK[o0 + i]; hf[w] = SHF[o0 + i]; }
      lists.push({ pk, hf, end: cnt.slice(1) }); }
    cache[fi] = lists;
  }
  function runLeaf(code: number): boolean {
    setRoot(fr.c);
    for (let d = a - 1; d >= 0; d--) { A[d] = code % 18; code = Math.floor(code / 18); }
    for (let d = 0; d < a; d++) push(d, A[d]);
    return leaf(a);
  }
  // resumable search position: target T, then k (non-G1 moves), view v, axis, prefix length a, leaf index li
  T = 20; let v = 0, ax = 0, li = 0, done = false; k = 0; a = 0;
  function run(add: number) {
    budget = nodes + add;
    while (!done && nodes <= budget) {
      if (k > T) { done = true; break; }
      const amax = Math.min(AMAX, v ? (k - 1) >> 1 : k >> 1);
      if (a > amax) { a = 0; li = 0; if (++ax === 3) { ax = 0; if (++v === 2) { v = 0; k++; } } continue; }
      const fi = v * 3 + ax; fr = frames[fi]; if (!cache[fi]) buildCache(fi);
      b = k - a; const L = cache[fi][a], n = L.end[b < 15 ? b : 15];
      for (; li < n; li++) {
        if (L.hf[li] > T) continue; nodes++;
        if (runLeaf(L.pk[li])) { T = best!.length - 1; break; } // retry the same leaf at the shorter target
        if (nodes > budget) break;
      }
      if (li >= n) { li = 0; a++; }
    }
    return best;
  }
  return { cube, run, get best() { return best; }, get done() { return done; }, get nodes() { return nodes; } };
}
// ---- facelets -> cubie ----
const FACES = 'URFDLB', ft = (s: string) => 9 * FACES.indexOf(s[0]) + Number(s[1]) - 1;
const CF = ['U9R1F3', 'U7F1L3', 'U1L1B3', 'U3B1R3', 'D3F9R7', 'D1L9F7', 'D7B9L7', 'D9R9B7'].map((s) => [ft(s.slice(0, 2)), ft(s.slice(2, 4)), ft(s.slice(4))]);
const EF = ['U6R2', 'U8F2', 'U4L2', 'U2B2', 'D6R8', 'D2F8', 'D4L8', 'D8B8', 'F6R4', 'F4L6', 'B6L4', 'B4R6'].map((s) => [ft(s.slice(0, 2)), ft(s.slice(2))]);
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'], EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s: string): Cb {
  const c = solved();
  for (let i = 0; i < 8; i++) { let o = 0; while (s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++; c.cp[i] = CC.indexOf(s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]]); c.co[i] = o; }
  for (let i = 0; i < 12; i++) { const x = s[EF[i][0]], y = s[EF[i][1]]; let j = EC.indexOf(x + y), o = 0; if (j < 0) { j = EC.indexOf(y + x); o = 1; } c.ep[i] = j; c.eo[i] = o; }
  return c;
}
const SOLVED = key(solved());
const ids = readdirSync(I).sort();
const cubes = ids.map((id) => fromFacelets(readFileSync(`${I}/${id}/cube.txt`, 'utf8').trim()));
const out = (id: string, sol: number[]) => { mkdirSync(`${O}/${id}`, { recursive: true }); writeFileSync(`${O}/${id}/solution.txt`, sol.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ') + '\n'); };
const solvers = cubes.map(makeSolver);
const B1 = 5e6, TOT = 70e6;
let used = 0;
for (const sv of solvers) { sv.run(B1); used += sv.nodes; }
// rollover: spend what is left in chunks on unfinished cubes, longest current answer first
for (let round = 0; used < TOT && round < 1000; round++) {
  const live = solvers.filter((sv) => !sv.done); if (!live.length) break;
  live.sort((x, y) => (y.best?.length ?? 99) - (x.best?.length ?? 99));
  const sv = live[0]; const before = sv.nodes; sv.run(Math.min(2e6, TOT - used)); used += sv.nodes - before;
  // rotate equal-length cubes fairly: push the served solver to the end by marking
  solvers.push(solvers.splice(solvers.indexOf(sv), 1)[0]);
}
for (let i = 0; i < cubes.length; i++) {
  const sv = solvers.find((x) => x.cube === cubes[i])!;
  let sol = sv.best ?? []; let c = cubes[i]; for (const m of sol) c = mul(c, MOVES[m]);
  if (key(c) !== SOLVED) sol = [];
  out(ids[i], sol); lg(ids[i], sol.length, 'nodes', sv.nodes, sv.done ? 'exhausted' : '');
}
lg('done', used);
