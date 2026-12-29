// 256×256 푸리에 변환, 코일 합치기, 표본 고르기, 압축 센싱. 화면과 작업자, 시험이 함께 쓴다
var KSPACE_FN = function (g) {
  const N = 256, LOG = 8, rev = new Uint16Array(N), co = new Float32Array(N / 2), si = new Float32Array(N / 2); for (let i = 0; i < N; i++) { let r = 0; for (let b = 0; b < LOG; b++) if (i >> b & 1) r |= 1 << (LOG - 1 - b); rev[i] = r; } for (let i = 0; i < N / 2; i++) { co[i] = Math.cos(2 * Math.PI * i / N); si[i] = Math.sin(2 * Math.PI * i / N); }
  const tr = new Float32Array(N), ti = new Float32Array(N), Q = 1 / Math.sqrt(N);
  // 한 줄 변환. 가운데를 0번으로 보고(앞뒤로 반씩 돌려 놓음) 크기를 지키는 꼴. s=+1이면 신호→영상
  function line(re, im, o, d, s) { for (let i = 0; i < N; i++) { const j = o + (rev[i] ^ 128) * d; tr[i] = re[j]; ti[i] = im[j]; } for (let h = 1; h < N; h <<= 1) { const st = N / 2 / h; for (let i = 0; i < N; i += 2 * h) for (let k = 0; k < h; k++) { const c = co[k * st], w = s * si[k * st], a = i + k, b = a + h, x = tr[b] * c - ti[b] * w, y = tr[b] * w + ti[b] * c; tr[b] = tr[a] - x; ti[b] = ti[a] - y; tr[a] += x; ti[a] += y; } } for (let i = 0; i < N; i++) { const j = o + (i ^ 128) * d; re[j] = tr[i] * Q; im[j] = ti[i] * Q; } }
  function fft2(re, im, s) { for (let y = 0; y < N; y++) line(re, im, y * N, 1, s); for (let x = 0; x < N; x++) line(re, im, x, N, s); }
  // 눌러 적은 자료를 코일마다 [실수, 허수] 256×256으로 편다
  function unpack(o) { const b = typeof atob === 'function' ? Uint8Array.from(atob(o.d), c => c.charCodeAt(0)) : Uint8Array.from(Buffer.from(o.d, 'base64')), a = new Int16Array(b.buffer), K = []; let p = 0; for (let c = 0; c < 4; c++) { const re = new Float32Array(N * N), im = new Float32Array(N * N); for (let y = 0; y < N; y++) for (let x = 0; x < o.n; x++) for (const z of [re, im]) { const v = a[p++] / 32767; z[y * N + o.c0 + x] = Math.sign(v) * v * v * o.m; } K.push([re, im]); } return K; }
  const rss = I => { const o = new Float32Array(N * N); for (const [r, i] of I) for (let k = 0; k < o.length; k++) o[k] += r[k] * r[k] + i[k] * i[k]; for (let k = 0; k < o.length; k++) o[k] = Math.sqrt(o[k]); return o; };
  const masked = (K, M) => K.map(([r, i]) => { const a = new Float32Array(N * N), b = new Float32Array(N * N); for (let k = 0; k < a.length; k++) if (M[k]) { a[k] = r[k]; b[k] = i[k]; } return [a, b]; });
  const zero = (K, M) => { const I = masked(K, M); for (const [r, i] of I) fft2(r, i, 1); return rss(I); };
  // 직교 웨이블릿(도브시 4), 세 단계
  const H = [.48296291314469025, .8365163037378079, .22414386804185735, -.12940952255092145], G = [H[3], -H[2], H[1], -H[0]], t = new Float32Array(N);
  function dwt(a, n, inv) { const run = (o, d) => { if (!inv) { for (let i = 0; i < n / 2; i++) { let l = 0, h = 0; for (let k = 0; k < 4; k++) { const v = a[o + (2 * i + k) % n * d]; l += H[k] * v; h += G[k] * v; } t[i] = l; t[i + n / 2] = h; } } else { t.fill(0, 0, n); for (let i = 0; i < n / 2; i++) { const l = a[o + i * d], h = a[o + (i + n / 2) * d]; for (let k = 0; k < 4; k++) t[(2 * i + k) % n] += H[k] * l + G[k] * h; } } for (let i = 0; i < n; i++) a[o + i * d] = t[i]; }; if (!inv) { for (let y = 0; y < n; y++) run(y * N, 1); for (let x = 0; x < n; x++) run(x, N); } else { for (let x = 0; x < n; x++) run(x, N); for (let y = 0; y < n; y++) run(y * N, 1); } }
  // 압축 센싱: 찍은 신호는 지키면서 웨이블릿으로 성긴 영상을 찾는다(FISTA). 네 코일의 같은 자리를 함께 줄이고, 되풀이마다 격자를 옮겨 네모 자국을 막는다
  function cs(K, M, { it = 30, lam = .012, tick } = {}) {
    const Y = masked(K, M), X = Y.map(([r, i]) => [r.slice(), i.slice()]); for (const [r, i] of X) fft2(r, i, 1); let Z = X.map(([r, i]) => [r.slice(), i.slice()]), P = X.map(([r, i]) => [r.slice(), i.slice()]), th = 1, seed = 5; const roll = (a, dy, dx) => { const o = new Float32Array(N * N); for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) o[((y + dy) & 255) * N + ((x + dx) & 255)] = a[y * N + x]; return o; };
    for (let n = 0; n < it; n++) {
      for (let c = 0; c < 4; c++) { const [r, i] = Z[c], [a, b] = Y[c]; fft2(r, i, -1); for (let k = 0; k < r.length; k++) if (M[k]) { r[k] = a[k]; i[k] = b[k]; } fft2(r, i, 1); }
      const L = lam * (1 + 4 * Math.max(0, 1 - n / (it * .6))); seed = seed * 16807 % 2147483647; const dy = seed & 7, dx = seed >> 3 & 7; let W = Z.map(z => z.map(a => roll(a, dy, dx))); for (const w of W) for (const a of w) for (const s of [256, 128, 64]) dwt(a, s, false);
      for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { if (y < 32 && x < 32) continue; const k = y * N + x; let e = 0; for (const [r, i] of W) e += r[k] * r[k] + i[k] * i[k]; e = Math.sqrt(e); const f = e > L ? 1 - L / e : 0; for (const [r, i] of W) { r[k] *= f; i[k] *= f; } }
      for (const w of W) for (const a of w) for (const s of [64, 128, 256]) dwt(a, s, true); W = W.map(w => w.map(a => roll(a, -dy, -dx))); const t2 = (1 + Math.sqrt(1 + 4 * th * th)) / 2, q = (th - 1) / t2; th = t2; Z = W.map((w, c) => w.map((a, j) => { const p = P[c][j], o = new Float32Array(N * N); for (let k = 0; k < o.length; k++) o[k] = a[k] + q * (a[k] - p[k]); return o; })); P = W; tick?.((n + 1) / it);
    }
    for (let c = 0; c < 4; c++) { const [r, i] = P[c], [a, b] = Y[c]; fft2(r, i, -1); for (let k = 0; k < r.length; k++) if (M[k]) { r[k] = a[k]; i[k] = b[k]; } fft2(r, i, 1); } return rss(P);
  }
  // 덜 찍는 방법들. c0, n: 실제로 찍은 줄의 자리. 세로 한 줄이 한 번 찍기에 해당한다
  function mask(kind, c0, n) { const M = new Uint8Array(N * N), on = x => { for (let y = 0; y < N; y++) M[y * N + x] = 1; }, end = c0 + n; let seed = 12; const rnd = () => (seed = seed * 16807 % 2147483647) / 2147483647; if (kind === 'all') for (let x = c0; x < end; x++) on(x); if (kind === 'center') for (let x = 104; x < 153; x++) on(x); if (kind === 'edge') { for (let x = c0; x < end; x++) on(x); for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) if (Math.hypot(x - 128, y - 128) < 14) M[y * N + x] = 0; } if (kind === 'skip2') for (let x = c0 + (c0 & 1); x < end; x += 2) on(x); if (kind === 'skip4') for (let x = c0 + (4 - (c0 & 3) & 3); x < end; x += 4) on(x);
    if (kind === 'random') { const want = Math.round(n / 4), S = new Set(); for (let x = 128 - 9; x < 128 + 9; x++) S.add(x); while (S.size < want) { const x = Math.round(128 + (rnd() + rnd() + rnd() - 1.5) / 1.5 * n / 2 * 1.05); if (x >= c0 && x < end) S.add(x); } S.forEach(on); } return M; }
  const lines = M => { let n = 0; for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) if (M[y * N + x]) { n++; break; } return n; };
  // 머리 안에서의 오차(%): 다 찍은 영상과의 차이의 크기 / 다 찍은 영상의 크기
  const err = (a, f) => { let e = 0, s = 0; for (let k = 0; k < f.length; k++) if (f[k] > .12) { e += (a[k] - f[k]) ** 2; s += f[k] ** 2; } return Math.sqrt(e / s) * 100; };
  const api = { N, fft2, unpack, rss, zero, cs, mask, lines, err, dwt }; if (typeof module !== 'undefined') module.exports = api; else g.KS = api;
};
KSPACE_FN(typeof self !== 'undefined' ? self : this);
