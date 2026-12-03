(function () {
  'use strict';
  var bgCv = document.getElementById('bg');
  var bgCtx = bgCv ? bgCv.getContext('2d') : null;
  var cv = document.getElementById('stage');
  var ctx = cv.getContext('2d');
  var loveEl = document.querySelector('.love');
  var reduce = false;
  try { reduce = matchMedia('(prefers-reduced-motion: reduce)').matches; } catch (e) {}

  var seed = 7, WIND_STRENGTH = 0.55, W = 0, H = 0, VW = 0, VH = 0, OX = 0, OY = 0, dpr = 1;
  var scene = null, puzzle = null, raf = 0, buildTimer = 0, introStart = 0, introShown = false;

  // ---------- math ----------
  function rng32(a) {
    return function () {
      a |= 0; a = a + 0x6D2B79F5 | 0;
      var t = Math.imul(a ^ a >>> 15, 1 | a);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }
  function makeNoise(rnd) {
    var g = new Float32Array(256);
    for (var i = 0; i < 256; i++) g[i] = rnd();
    function h(x, y) { return g[((x * 73856093) ^ (y * 19349663)) & 255]; }
    return function (x, y) {
      var xi = Math.floor(x), yi = Math.floor(y), fx = x - xi, fy = y - yi;
      var sx = fx * fx * (3 - 2 * fx), sy = fy * fy * (3 - 2 * fy);
      var a = h(xi, yi), b = h(xi + 1, yi), c = h(xi, yi + 1), d = h(xi + 1, yi + 1);
      return a + (b - a) * sx + (c - a) * sy + (a - b - c + d) * sx * sy;
    };
  }
  function add(a, b) { return [a[0] + b[0], a[1] + b[1], a[2] + b[2]]; }
  function sub(a, b) { return [a[0] - b[0], a[1] - b[1], a[2] - b[2]]; }
  function mul(a, s) { return [a[0] * s, a[1] * s, a[2] * s]; }
  function dot(a, b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
  function cross(a, b) { return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]; }
  function norm(a) { var l = Math.hypot(a[0], a[1], a[2]) || 1; return [a[0] / l, a[1] / l, a[2] / l]; }
  function clamp01(x) { return x < 0 ? 0 : x > 1 ? 1 : x; }
  function sstep(a, b, x) { x = clamp01((x - a) / (b - a)); return x * x * (3 - 2 * x); }
  function mix(a, b, t) { return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t]; }
  function c255(v) { return v < 0 ? 0 : v > 255 ? 255 : Math.round(v); }
  function rgb(c, m, ad) { m = m || 1; ad = ad || 0; return 'rgb(' + c255(c[0] * m + ad) + ',' + c255(c[1] * m + ad) + ',' + c255(c[2] * m + ad) + ')'; }
  function rgba(c, m, ad, al) { return 'rgba(' + c255(c[0] * m + ad) + ',' + c255(c[1] * m + ad) + ',' + c255(c[2] * m + ad) + ',' + al + ')'; }
  function bez(p0, pc, p1, t) {
    var a = (1 - t) * (1 - t), b = 2 * (1 - t) * t, c = t * t;
    return [a * p0[0] + b * pc[0] + c * p1[0], a * p0[1] + b * pc[1] + c * p1[1], a * p0[2] + b * pc[2] + c * p1[2]];
  }
  function basis(n) {
    var h = Math.abs(n[1]) < 0.9 ? [0, 1, 0] : [1, 0, 0];
    var e1 = norm(cross(h, n));
    return { e1: e1, e2: cross(n, e1) };
  }
  // Scene units are fractions of the canvas width; y points down, z points at the viewer.
  function P(p) { return [p[0] * W, p[1] * W, p[2]]; }

  var C = {
    deep: [120, 8, 52], crim: [198, 18, 74], hot: [238, 54, 144], rim: [232, 160, 236],
    org: [236, 118, 24], yel: [222, 230, 64], grn: [132, 202, 58],
    spotD: [84, 4, 36], spotO: [200, 64, 18]
  };
  var LIGHT = norm([-0.45, -0.55, 0.7]);
  var HALF = norm(add(LIGHT, [0, 0, 1]));

  // ---------- surface: a petal-like sheet bent along an arc ----------
  function curved(o) {
    var r = add(mul(o.e1, Math.cos(o.phi)), mul(o.e2, Math.sin(o.phi)));
    var t = add(mul(o.e1, -Math.sin(o.phi)), mul(o.e2, Math.cos(o.phi)));
    var n = o.n, M = 64, th = [], rad = [0], h = [0], i;
    for (i = 0; i <= M; i++) th.push(o.th0 + (o.th1 - o.th0) * Math.pow(i / M, o.thp || 1.25));
    for (i = 0; i < M; i++) {
      rad.push(rad[i] + Math.sin(th[i]) * o.L / M);
      h.push(h[i] + Math.cos(th[i]) * o.L / M);
    }
    return function (u, v) {
      var f = u * M, k = Math.min(M - 1, Math.floor(f)), q = f - k;
      var rd = rad[k] + (rad[k + 1] - rad[k]) * q;
      var hh = h[k] + (h[k + 1] - h[k]) * q;
      var tt = th[k] + (th[k + 1] - th[k]) * q;
      var av = Math.abs(v);
      var w = o.Wd * Math.pow(Math.sin(Math.PI * Math.pow(u, o.peak || 1.1)), o.wexp || 0.8) *
        (1 + (o.wob || 0.09) * Math.sin(u * 9 + o.ph2)) * (1 + o.asym * v);
      var rip = o.rip * o.L * Math.sin(u * 13 + o.ph + v * 1.8) * av * av * Math.min(1, u * 2.2);
      var cup = w * av * av * (o.cup0 - o.cup1 * u);
      var tw = o.tw * u * u;
      var nl = add(mul(r, -Math.cos(tt)), mul(n, Math.sin(tt)));
      var side = add(mul(t, Math.cos(tw)), mul(nl, Math.sin(tw)));
      return add(add(o.c, add(mul(r, rd), mul(n, hh))), add(mul(nl, cup + rip), mul(side, v * w)));
    };
  }

  // ---------- paint one surface into its own canvas ("sprite") ----------
  function buildSprite(spec, rnd) {
    var nu = spec.nu, nv = spec.nv, mid = nv >> 1, i, j, n;
    var g = [];
    for (i = 0; i <= nu; i++) {
      var row = [];
      for (j = 0; j <= nv; j++) {
        var p = spec.fn(i / nu, j / nv * 2 - 1), s = P(p);
        row.push({ p: p, x: s[0], y: s[1] });
      }
      g.push(row);
    }
    var shade = [], gloss = [];
    for (i = 0; i <= nu; i++) {
      var sr = [], gr = [];
      for (j = 0; j <= nv; j++) {
        var i0 = Math.max(0, i - 1), i1 = Math.min(nu, i + 1), j0 = Math.max(0, j - 1), j1 = Math.min(nv, j + 1);
        var nn = norm(cross(sub(g[i1][j].p, g[i0][j].p), sub(g[i][j1].p, g[i][j0].p)));
        if (nn[2] < 0) nn = mul(nn, -1);
        sr.push(0.5 + 0.7 * Math.max(0, dot(nn, LIGHT)));
        gr.push((spec.gloss || 0) * Math.pow(Math.max(0, dot(nn, HALF)), 26));
      }
      shade.push(sr); gloss.push(gr);
    }
    var B = g[0][mid], T = g[nu][mid];
    var ang = Math.atan2(T.y - B.y, T.x - B.x), ca = Math.cos(ang), sa = Math.sin(ang);
    var minX = 1e9, maxX = -1e9, minY = 1e9, maxY = -1e9;
    for (i = 0; i <= nu; i++) for (j = 0; j <= nv; j++) {
      var q = g[i][j], dx = q.x - B.x, dy = q.y - B.y;
      q.lx = dx * ca + dy * sa; q.ly = -dx * sa + dy * ca;
      if (q.lx < minX) minX = q.lx; if (q.lx > maxX) maxX = q.lx;
      if (q.ly < minY) minY = q.ly; if (q.ly > maxY) maxY = q.ly;
    }
    var pad = Math.ceil((spec.pad || 0.03) * W);
    var cw = Math.ceil(maxX - minX + 2 * pad), ch = Math.ceil(maxY - minY + 2 * pad);
    var ox = pad - minX, oy = pad - minY;
    var cvs = document.createElement('canvas');
    cvs.width = Math.max(1, Math.round(cw * dpr)); cvs.height = Math.max(1, Math.round(ch * dpr));
    var x = cvs.getContext('2d');
    var kx = cvs.width / cw, ky = cvs.height / ch;
    x.setTransform(kx, 0, 0, ky, ox * kx, oy * ky);

    function pt(u, v) {
      var fi = clamp01(u) * nu, fj = clamp01((v + 1) / 2) * nv;
      var ii = Math.min(nu - 1, Math.floor(fi)), jj = Math.min(nv - 1, Math.floor(fj));
      var a1 = fi - ii, b1 = fj - jj;
      var p00 = g[ii][jj], p10 = g[ii + 1][jj], p01 = g[ii][jj + 1], p11 = g[ii + 1][jj + 1];
      return [
        (p00.lx * (1 - a1) + p10.lx * a1) * (1 - b1) + (p01.lx * (1 - a1) + p11.lx * a1) * b1,
        (p00.ly * (1 - a1) + p10.ly * a1) * (1 - b1) + (p01.ly * (1 - a1) + p11.ly * a1) * b1,
        ii, jj
      ];
    }
    function outline() {
      x.beginPath();
      for (var a = 0; a <= nu; a++) { var q1 = g[a][0]; if (a) x.lineTo(q1.lx, q1.ly); else x.moveTo(q1.lx, q1.ly); }
      for (var b = nu; b >= 0; b--) { var q2 = g[b][nv]; x.lineTo(q2.lx, q2.ly); }
      x.closePath();
    }

    x.lineJoin = 'round'; x.lineCap = 'round';
    if (spec.glow) {
      x.save(); outline();
      x.shadowColor = spec.glow; x.shadowBlur = (spec.glowBlur || 7) * ky;
      x.strokeStyle = spec.glow; x.lineWidth = 2.5; x.stroke();
      x.restore();
    }
    // surface cells, lit by the sheet's own normal
    for (i = 0; i < nu; i++) for (j = 0; j < nv; j++) {
      var u = (i + 0.5) / nu, v = ((j + 0.5) / nv) * 2 - 1;
      var col = spec.color(u, v);
      var sh = (shade[i][j] + shade[i + 1][j] + shade[i][j + 1] + shade[i + 1][j + 1]) / 4;
      var gg = (gloss[i][j] + gloss[i + 1][j] + gloss[i][j + 1] + gloss[i + 1][j + 1]) / 4 * 255;
      var cs = rgb(col, sh, gg);
      x.fillStyle = cs; x.strokeStyle = cs; x.lineWidth = 0.8;
      x.beginPath();
      x.moveTo(g[i][j].lx, g[i][j].ly); x.lineTo(g[i + 1][j].lx, g[i + 1][j].ly);
      x.lineTo(g[i + 1][j + 1].lx, g[i + 1][j + 1].ly); x.lineTo(g[i][j + 1].lx, g[i][j + 1].ly);
      x.closePath(); x.fill(); x.stroke();
    }
    // dark papillae
    if (spec.spots) {
      for (n = 0; n < spec.spots; n++) {
        var su = 0.02 + rnd() * 0.95, sv = rnd() * 2 - 1;
        if (rnd() > spec.spotP(su, sv)) continue;
        var sp = pt(su, sv), r = (0.0017 + 0.0030 * Math.pow(rnd(), 1.8)) * W;
        x.fillStyle = rgb(spec.spotCol(su, sv), Math.min(1.1, shade[sp[2]][sp[3]] + 0.15));
        x.beginPath(); x.ellipse(sp[0], sp[1], r * 1.25, r, 0, 0, 6.283); x.fill();
        if (r > 0.0030 * W) {
          x.fillStyle = 'rgba(255,120,150,0.28)';
          x.beginPath(); x.ellipse(sp[0] - r * 0.3, sp[1] - r * 0.3, r * 0.4, r * 0.28, 0, 0, 6.283); x.fill();
        }
      }
    }
    // velvet fur along the length
    if (spec.fur) {
      for (n = 0; n < spec.fur; n++) {
        var fu = rnd() * 0.95, fv = rnd() * 2 - 1;
        var p0 = pt(fu, fv), p1 = pt(fu + 0.04 + rnd() * 0.03, fv + (rnd() - 0.5) * 0.04);
        x.strokeStyle = rgba(spec.color(fu, fv), shade[p0[2]][p0[3]] * 1.3, 22, (0.2 + rnd() * 0.15).toFixed(2));
        x.lineWidth = 0.5 + rnd() * 0.5;
        x.beginPath(); x.moveTo(p0[0], p0[1]); x.lineTo(p1[0], p1[1]); x.stroke();
      }
    }
    if (spec.rim) { outline(); x.strokeStyle = spec.rim; x.lineWidth = 1.3; x.stroke(); }
    // fringe of pale hairs
    if (spec.hairs) {
      var hl = spec.hairLen * W;
      function hair(bx, by, dx2, dy2, len) {
        var d = Math.hypot(dx2, dy2) || 1; dx2 /= d; dy2 /= d;
        var jit = (rnd() - 0.5) * 1.0, cx = dx2 * Math.cos(jit) - dy2 * Math.sin(jit), cy = dx2 * Math.sin(jit) + dy2 * Math.cos(jit);
        var sx = bx - cx * 1.5, sy = by - cy * 1.5, ex = sx + cx * len, ey = sy + cy * len;
        var bend = (rnd() - 0.5) * len * 0.5;
        x.strokeStyle = 'rgba(' + spec.hairCol[0] + ',' + spec.hairCol[1] + ',' + spec.hairCol[2] + ',' + (0.3 + rnd() * 0.5).toFixed(2) + ')';
        x.lineWidth = 0.45 + rnd() * 0.5;
        x.beginPath(); x.moveTo(sx, sy);
        x.quadraticCurveTo((sx + ex) / 2 - cy * bend, (sy + ey) / 2 + cx * bend, ex, ey);
        x.stroke();
      }
      for (i = 2; i < nu; i++) {
        var mq = g[i][mid], uu = i / nu, fade = sstep(0.04, 0.2, uu);
        for (var side = 0; side < 2; side++) {
          var eq = g[i][side ? nv : 0];
          for (var k = 0; k < spec.hairs; k++) {
            hair(eq.lx, eq.ly, eq.lx - mq.lx, eq.ly - mq.ly, hl * (0.3 + 0.7 * Math.pow(rnd(), 0.8)) * fade);
          }
        }
      }
      var tq = g[nu][mid], tq2 = g[nu - 3][mid];
      for (n = 0; n < spec.hairs * 4; n++) hair(tq.lx, tq.ly, tq.lx - tq2.lx, tq.ly - tq2.ly, hl * (0.4 + 0.9 * rnd()));
    }
    // dew
    for (n = 0; n < (spec.drops || 0); n++) {
      var dp = pt(0.15 + rnd() * 0.7, (rnd() - 0.5) * 1.4), dr = (0.0035 + 0.005 * rnd()) * W;
      x.fillStyle = 'rgba(255,255,255,0.10)';
      x.beginPath(); x.arc(dp[0], dp[1], dr, 0, 6.283); x.fill();
      x.strokeStyle = 'rgba(255,235,245,0.5)'; x.lineWidth = 0.6; x.stroke();
      x.fillStyle = 'rgba(255,255,255,0.95)';
      x.beginPath(); x.arc(dp[0] - dr * 0.3, dp[1] - dr * 0.3, dr * 0.26, 0, 6.283); x.fill();
      x.fillStyle = 'rgba(255,255,255,0.35)';
      x.beginPath(); x.arc(dp[0] + dr * 0.3, dp[1] + dr * 0.35, dr * 0.12, 0, 6.283); x.fill();
    }
    return {
      cv: cvs, cw: cw, ch: ch, ox: ox, oy: oy, kx: kx, ky: ky,
      bx: B.x, by: B.y, a: ang, K: spec.K || 6, z: g[nu >> 1][mid].p[2], ph: rnd() * 6.283
    };
  }

  // ---------- colours ----------
  function throat(u, v, yel) {
    var av = Math.abs(v), bw = 0.13 + 0.34 * Math.pow(1 - u, 2.2);
    return Math.exp(-(av * av) / (bw * bw)) * (1 - sstep(0.42 * yel + 0.2, 0.9, u));
  }
  function lilyColor(F, N, u, v) {
    var av = Math.abs(v), nz = N(u * 3.1 + F.s1, v * 2.0 + F.s2), nf = N(u * 8 + F.s2, v * 6 + F.s1);
    var c = mix(C.deep, C.crim, sstep(0, 0.5, u));
    c = mix(c, C.hot, sstep(0.4, 1, u) * (0.12 + 0.5 * nz));
    c = mix(c, C.hot, nz * 0.10);
    c = mix(c, C.rim, Math.pow(av, 4) * 0.5 + sstep(0.9, 1, u) * 0.35);
    var bw = 0.13 + 0.34 * Math.pow(1 - u, 2.2);
    var t = throat(u, v, F.yel);
    var oh = Math.exp(-(av * av) / (bw * bw * 3.5)) * (1 - sstep(0.3, 0.78, u));
    c = mix(c, C.org, oh * 0.6);
    c = mix(c, C.yel, t * 0.95);
    c = mix(c, C.grn, t * (1 - sstep(0, 0.5, u)) * 0.7);
    var vein = 1 + 0.09 * Math.cos(v * 26 + nz * 4) * (1 - t) + (nf - 0.5) * 0.14;
    return [c[0] * vein, c[1] * vein, c[2] * vein];
  }
  function spotP(u, v) {
    var av = Math.abs(v);
    return sstep(0.03, 0.13, u) * (1 - sstep(0.5, 0.92, u) * 0.85) * (0.3 + 0.7 * (1 - av * av));
  }
  function paleColor(N, u, v) {
    var av = Math.abs(v), nz = N(u * 3 + 5, v * 2 + 9);
    var c = mix([186, 216, 60], [222, 224, 96], sstep(0.2, 0.9, u));
    c = mix(c, [214, 150, 170], Math.pow(av, 3) * 0.45 * (0.4 + nz));
    c = mix(c, [210, 176, 196], sstep(0.9, 1, u) * 0.35);
    c = mix(c, [96, 168, 52], Math.exp(-(av * av) / 0.012) * 0.5 * (1 - sstep(0.6, 1, u)));
    var vein = 1 + 0.08 * Math.cos(v * 20 + nz * 3);
    return [c[0] * vein, c[1] * vein, c[2] * vein];
  }
  function budColor(N, u, v) {
    var av = Math.abs(v), nz = N(u * 2.2 + 3, v * 1.7);
    var c = mix([34, 130, 40], [142, 216, 64], sstep(0.1, 0.95, u));
    c = mix(c, [192, 238, 112], Math.exp(-(av * av) / 0.02) * 0.8);
    c = mix(c, [26, 98, 36], Math.pow(av, 3) * 0.6);
    c = mix(c, [176, 228, 92], (nz - 0.5) * 0.3 + 0.12);
    return c;
  }
  function leafColor(N, u, v) {
    var av = Math.abs(v), nz = N(u * 3, v * 2 + 7);
    var c = mix([14, 78, 24], [46, 152, 48], 1 - av * av);
    c = mix(c, [120, 198, 84], Math.exp(-(av * av) / 0.006) * 0.75);
    var sv = Math.sin((u * 13 + av * 3.2) * Math.PI);
    c = mix(c, [92, 176, 70], sstep(0.88, 1, sv) * 0.35);
    c = mix(c, [22, 100, 34], (nz - 0.5) * 0.4 + 0.2);
    return c;
  }

  // ---------- parts ----------
  function makeFlower(def, rnd, N) {
    var F = {
      c: def.c, n: norm(def.n), L: def.L, roll: def.roll, yel: def.yel, sphi: def.sphi,
      s1: rnd() * 50, s2: rnd() * 50, ph: rnd() * 6.283, mdx: 0.016, mdy: 0.005
    };
    var b = basis(F.n); F.e1 = b.e1; F.e2 = b.e2;
    var P0 = P(F.c); F.x = P0[0]; F.y = P0[1];
    F.petals = [];
    for (var k = 0; k < 6; k++) {
      var kind = k % 2;
      var o = {
        c: F.c, n: F.n, e1: F.e1, e2: F.e2, phi: F.roll + k * Math.PI / 3,
        L: F.L * (0.88 + rnd() * 0.26) * (kind ? 0.95 : 1.04),
        th0: 0.85 + rnd() * 0.25, th1: 1.65 + rnd() * 0.45, thp: 1.25, peak: 1.0, wexp: 0.6, wob: 0.15,
        ph: rnd() * 6.28, ph2: rnd() * 6.28, asym: (rnd() - 0.5) * 0.3, tw: (rnd() - 0.5) * 1.4,
        rip: 0.17, cup0: 0.30, cup1: 0.55
      };
      o.Wd = o.L * (kind ? 0.37 : 0.29);
      F.petals.push(buildSprite({
        nu: 40, nv: 22, fn: curved(o),
        color: function (u, v) { return lilyColor(F, N, u, v); },
        spots: 700, spotP: spotP,
        spotCol: function (u, v) { return mix(C.spotD, C.spotO, Math.pow(throat(u, v, F.yel), 0.6)); },
        fur: 1200, hairs: 4, hairLen: 0.022, hairCol: [238, 206, 255],
        glow: 'rgba(226,150,255,0.8)', glowBlur: 7, rim: 'rgba(248,214,255,0.5)',
        drops: 5, gloss: 0.10, K: 6
      }, rnd));
    }
    F.petals.sort(function (a, b2) { return a.z - b2.z; });

    F.stam = [];
    for (var s = 0; s < 7; s++) {
      var pist = s === 3;
      var phi = F.sphi + (s - 3) * 0.22 + (rnd() - 0.5) * 0.12;
      var r = add(mul(F.e1, Math.cos(phi)), mul(F.e2, Math.sin(phi)));
      var tt = add(mul(F.e1, -Math.sin(phi)), mul(F.e2, Math.cos(phi)));
      var len = F.L * (pist ? 0.98 : 0.62 + rnd() * 0.22), sd = (s - 3) * 0.06 * len + 0.16 * len;
      var p0 = F.c;
      var p1 = add(F.c, add(mul(F.n, len * 0.45), add(mul(r, len * 0.3), mul(tt, sd * 1.6))));
      var p2 = add(F.c, add(mul(F.n, len * 0.25), add(mul(r, len * 0.76), mul(tt, sd * 0.6))));
      var pts = [];
      for (var i = 0; i <= 16; i++) { var qq = P(bez(p0, p1, p2, i / 16)); pts.push([qq[0] - F.x, qq[1] - F.y]); }
      var dots = [];
      for (var d = 0; d < 9; d++) dots.push([(rnd() - 0.5) * 1.6, (rnd() - 0.5) * 1.2]);
      F.stam.push({ pts: pts, pist: pist, ph: rnd() * 6.283, ang: (rnd() < 0.5 ? 1 : -1) * (1.1 + rnd() * 0.5), dots: dots });
    }
    return F;
  }

  function makeLeaf(base, dir, L, Wd, droop, rnd, N) {
    var d = norm(dir), t = norm(cross(d, [0, 0, 1])), ph = rnd() * 6.28;
    var fn = function (u, v) {
      var w = Wd * Math.pow(Math.sin(Math.PI * Math.pow(u, 0.75)), 0.85) * (1 + 0.06 * Math.sin(u * 11 + ph));
      var av = Math.abs(v);
      var p = add(add(base, mul(d, L * u)), add([0, droop * L * u * u, 0], mul(t, v * w)));
      p[2] += 0.10 * w * av * av + 0.012 * L * Math.sin(u * 9 + ph + v * 2) * av;
      return p;
    };
    var sp = buildSprite({
      nu: 30, nv: 12, fn: fn, color: function (u, v) { return leafColor(N, u, v); },
      drops: 5, gloss: 0.45, K: 5, pad: 0.02
    }, rnd);
    var bp = P(base);
    return { sp: sp, x: bp[0], y: bp[1], ph: rnd() * 6.283, mdx: 0, mdy: 0 };
  }

  function makeCluster(base, n, sepals, mk, rnd) {
    var b = basis(norm(n)), sprites = [];
    for (var k = 0; k < sepals; k++) {
      var o = mk(k, b, rnd);
      o.c = base; o.n = norm(n); o.e1 = b.e1; o.e2 = b.e2;
      sprites.push(o.spec(o, rnd));
    }
    sprites.sort(function (a, c2) { return a.z - c2.z; });
    var bp = P(base);
    return { sprites: sprites, x: bp[0], y: bp[1], ph: rnd() * 6.283, mdx: 0.014, mdy: 0.006, pend: 0 };
  }

  function buildScene() {
    var rnd = rng32(seed * 977 + 13), N = makeNoise(rnd);
    function j(a) { return (rnd() - 0.5) * a; }
    var S = { leaves: [], clusters: [], flowers: [], stems: [] };

    // leaves sit behind everything
    S.leaves.push(makeLeaf([0.53, 0.69, -0.1], [-1, -0.18, 0], 0.24, 0.062, 0.10, rnd, N));
    S.leaves.push(makeLeaf([0.56, 1.1, -0.1], [0.42, -1, 0], 0.30, 0.050, 0.05, rnd, N));
    S.leaves.push(makeLeaf([0.59, 0.41, -0.1], [-0.85, -0.5, 0], 0.17, 0.040, 0.08, rnd, N));
    S.leaves.push(makeLeaf([0.52, 1.28, -0.1], [0.06, -1, 0], 0.26, 0.042, 0.02, rnd, N));
    S.leaves.push(makeLeaf([0.64, 0.86, -0.1], [1, -0.25, 0], 0.15, 0.034, 0.08, rnd, N));

    // top bud: three sepals folded around an axis
    var topBase = [0.603, 0.245, 0.05];
    var top = makeCluster(topBase, [0.42, -0.9, 0.28], 3, function (k, b, r2) {
      var L = 0.27;
      return {
        phi: k * 2.094 + r2() * 0.3, L: L, Wd: L * 0.25, th0: 0.10, th1: 0.25, thp: 1.2, peak: 1.0, wexp: 0.9,
        ph: r2() * 6, ph2: r2() * 6, asym: (r2() - 0.5) * 0.2, tw: 0, rip: 0.02, cup0: 0.35, cup1: 0.1,
        spec: function (o, r3) {
          return buildSprite({
            nu: 34, nv: 16, fn: curved(o), color: function (u, v) { return budColor(N, u, v); },
            drops: 7, gloss: 0.5, K: 4, pad: 0.02
          }, r3);
        }
      };
    }, rnd);
    top.mdx = 0.01; top.mdy = 0.004;
    S.clusters.push(top);

    // bottom hanging buds, yellow-green
    function hang(base, n, L, count) {
      return makeCluster(base, n, count, function (k, b, r2) {
        return {
          phi: k * (Math.PI * 2 / count) + r2() * 0.4, L: L * (0.9 + r2() * 0.2), Wd: L * 0.22,
          th0: 0.12 + r2() * 0.08, th1: 0.85 + r2() * 0.3, thp: 1.3, peak: 1.0, wexp: 0.85,
          ph: r2() * 6, ph2: r2() * 6, asym: (r2() - 0.5) * 0.3, tw: (r2() - 0.5) * 0.8, rip: 0.06, cup0: 0.4, cup1: 0.3,
          spec: function (o, r3) {
            return buildSprite({
              nu: 30, nv: 16, fn: curved(o), color: function (u, v) { return paleColor(N, u, v); },
              fur: 500, hairs: 3, hairLen: 0.018, hairCol: [244, 236, 200],
              glow: 'rgba(236,226,170,0.45)', glowBlur: 5, rim: 'rgba(246,238,200,0.4)',
              drops: 4, gloss: 0.25, K: 4, pad: 0.03
            }, r3);
          }
        };
      }, rnd);
    }
    var hMain = hang([0.727 + j(0.01), 0.852, 0.05], [0.08, 1, 0.3], 0.28, 6);
    var hLeft = hang([0.700, 0.845, 0.03], [-0.38, 1, 0.15], 0.17, 4);
    var hRight = hang([0.752, 0.855, 0.03], [0.62, 1, 0.1], 0.18, 4);
    hMain.mdx = hLeft.mdx = hRight.mdx = 0.02; hMain.mdy = hLeft.mdy = hRight.mdy = 0.008;
    hMain.pend = hLeft.pend = hRight.pend = 1;
    S.clusters.push(hLeft, hRight, hMain);

    // three lilies
    var defs = [
      { c: [0.322 + j(0.016), 0.884 + j(0.016), 0.02], n: [-0.10 + j(0.16), 0.12 + j(0.16), 0.95], L: 0.305, roll: 0.6 + rnd(), sphi: Math.PI * 0.88, yel: 1.35 },
      { c: [0.327 + j(0.016), 0.331 + j(0.016), 0.00], n: [-0.18 + j(0.16), 0.05 + j(0.16), 0.95], L: 0.31, roll: 0.35 + rnd(), sphi: Math.PI * 1.2, yel: 1.0 },
      { c: [0.727 + j(0.016), 0.562 + j(0.016), 0.04], n: [0.28 + j(0.16), -0.12 + j(0.16), 0.92], L: 0.325, roll: 1.0 + rnd(), sphi: 0.1, yel: 1.05 }
    ];
    defs.forEach(function (d) { S.flowers.push(makeFlower(d, rnd, N)); });

    // stems: [anchor, control point (px), root x]
    var rootY = H + 0.03 * W;
    function stemTo(anchor, cx, cy, rx, w) {
      S.stems.push({ a: anchor, pc: [cx * W, cy * W], root: [rx * W, rootY], w: w * W });
    }
    stemTo(S.flowers[1], 0.44, 0.62, 0.50, 0.022);
    stemTo(S.flowers[2], 0.66, 0.97, 0.565, 0.024);
    stemTo(S.flowers[0], 0.42, 1.14, 0.485, 0.024);
    stemTo(top, 0.585, 0.80, 0.53, 0.016);
    stemTo(hMain, 0.70, 1.10, 0.58, 0.016);
    return S;
  }

  // ---------- animation & jigsaw puzzle intro ----------
  function easePuzzle(p) {
    if (p <= 0) return 0;
    if (p >= 1) return 1;
    var c1 = 0.65, c3 = c1 + 1, u = p - 1;
    return 1 + c3 * u * u * u + c1 * u * u;
  }
  function wind(t, x, y) {
    var gust = 0.6 + 0.4 * Math.sin(t * 0.37 + 1.1);
    return gust * (0.65 * Math.sin(t * 1.15 - x * 0.006 - y * 0.002) + 0.35 * Math.sin(t * 2.1 - x * 0.011 + 1.9));
  }
  function drawSprite(target, s, x, y, rot, bendFn) {
    var K = s.K, sw = s.cw / K;
    target.save(); target.translate(x, y); target.rotate(rot);
    for (var k = 0; k < K; k++) {
      var sx = k * sw, lx = sx - s.ox;
      if (k > 0 && lx > 0) { target.translate(lx, 0); target.rotate(bendFn(k)); target.translate(-lx, 0); }
      var w = Math.min(sw + 1.2, s.cw - sx);
      target.drawImage(s.cv, sx * s.kx, 0, w * s.kx, s.cv.height, sx - s.ox, -s.oy, w, s.ch);
    }
    target.restore();
  }
  function drawStem(target, p0, pc, p1, w) {
    var N = 36, pts = [], i;
    for (i = 0; i <= N; i++) {
      var tt = i / N, a = (1 - tt) * (1 - tt), b = 2 * (1 - tt) * tt, c = tt * tt;
      pts.push([a * p0[0] + b * pc[0] + c * p1[0], a * p0[1] + b * pc[1] + c * p1[1]]);
    }
    var passes = [[1.55, 'rgb(10,50,18)', 0], [1, 'rgb(26,104,38)', 0], [0.3, 'rgb(112,192,72)', -0.2]];
    target.lineCap = 'round';
    for (var p = 0; p < passes.length; p++) {
      target.strokeStyle = passes[p][1];
      for (i = 0; i < N; i++) {
        target.lineWidth = w * passes[p][0] * (0.7 + 0.45 * i / N);
        var off = w * passes[p][2];
        target.beginPath(); target.moveTo(pts[i][0] + off, pts[i][1]); target.lineTo(pts[i + 1][0] + off, pts[i + 1][1]); target.stroke();
      }
    }
  }
  function drawStamens(target, F, t, ws) {
    var cr = Math.cos(F.rot), sr = Math.sin(F.rot), hx = F.x + F.dx, hy = F.y + F.dy;
    target.lineCap = 'round'; target.lineJoin = 'round';
    for (var s = 0; s < F.stam.length; s++) {
      var st = F.stam[s], n = st.pts.length, pts = [], i;
      var fl = ws * (0.7 * Math.sin(t * 2.3 + st.ph) + 1.4 * F.w0), fl2 = ws * (0.5 * Math.sin(t * 1.9 + st.ph * 1.7) + 0.5 * F.w0);
      for (i = 0; i < n; i++) {
        var q = st.pts[i], tt = i / (n - 1), qq = tt * tt;
        var px = q[0] + fl * 0.035 * W * qq, py = q[1] + fl2 * 0.02 * W * qq;
        pts.push([px * cr - py * sr + hx, px * sr + py * cr + hy]);
      }
      var passes = st.pist
        ? [[0.015, 'rgb(86,134,36)'], [0.009, 'rgb(156,208,84)']]
        : [[0.012, 'rgb(70,122,30)'], [0.0072, 'rgb(184,220,76)']];
      for (var p = 0; p < 2; p++) {
        target.strokeStyle = passes[p][1]; target.lineWidth = passes[p][0] * W;
        target.beginPath(); target.moveTo(pts[0][0], pts[0][1]);
        for (i = 1; i < n; i++) target.lineTo(pts[i][0], pts[i][1]);
        target.stroke();
      }
      var e = pts[n - 1], e0 = pts[n - 3];
      if (st.pist) {
        var rb = 0.0105 * W;
        target.fillStyle = 'rgb(118,190,64)'; target.beginPath(); target.arc(e[0], e[1], rb, 0, 6.283); target.fill();
        target.fillStyle = 'rgba(226,255,150,0.8)'; target.beginPath(); target.arc(e[0] - rb * 0.3, e[1] - rb * 0.3, rb * 0.35, 0, 6.283); target.fill();
      } else {
        var ta = Math.atan2(e[1] - e0[1], e[0] - e0[0]) + st.ang;
        target.save(); target.translate(e[0], e[1]); target.rotate(ta);
        var rx = 0.044 * W, ry = 0.011 * W;
        target.fillStyle = 'rgb(205,92,22)'; target.beginPath(); target.ellipse(0, 0, rx, ry, 0, 0, 6.283); target.fill();
        target.fillStyle = 'rgb(238,142,42)'; target.beginPath(); target.ellipse(-rx * 0.05, -ry * 0.28, rx * 0.88, ry * 0.5, 0, 0, 6.283); target.fill();
        target.fillStyle = 'rgba(140,54,12,0.75)';
        for (var d = 0; d < st.dots.length; d++) {
          target.beginPath(); target.arc(st.dots[d][0] * rx * 0.7, st.dots[d][1] * ry * 0.8, W * 0.0014, 0, 6.283); target.fill();
        }
        target.restore();
      }
    }
  }
  function setDisp(o, t, ws) {
    var w0 = wind(t, o.x, o.y);
    o.w0 = w0;
    o.dx = ws * w0 * o.mdx * W;
    o.dy = ws * w0 * o.mdy * W + Math.sin(t * 0.9 + o.ph) * 0.003 * W * ws;
    o.rot = ws * (0.03 * w0 + (o.pend ? 0.04 * Math.sin(t * 1.3 + o.ph) : 0.012 * Math.sin(t * 1.1 + o.ph)));
  }
  function renderSceneTo(target, S, t, ws) {
    S.leaves.forEach(function (l) {
      var w0 = wind(t, l.x, l.y);
      drawSprite(target, l.sp, l.x, l.y, l.sp.a + ws * (0.03 * w0 + 0.025 * Math.sin(t * 1.6 + l.ph)), function (k) {
        return ws * (0.01 + 0.006 * k) * (Math.sin(t * 2.4 - k * 0.8 + l.ph) + 1.2 * w0);
      });
    });
    S.clusters.forEach(function (o) { setDisp(o, t, ws); });
    S.flowers.forEach(function (o) { setDisp(o, t, ws); });

    S.stems.forEach(function (s) {
      var a = s.a;
      drawStem(target, [a.x + a.dx, a.y + a.dy], [s.pc[0] + a.dx * 0.5, s.pc[1] + a.dy * 0.5], s.root, s.w);
    });

    S.clusters.forEach(function (o) {
      o.sprites.forEach(function (sp) {
        var swing = ws * (0.03 * Math.sin(t * 1.7 + sp.ph) + 0.03 * o.w0);
        drawSprite(target, sp, o.x + o.dx, o.y + o.dy, o.rot + sp.a + swing, function (k) {
          return ws * (0.01 + 0.006 * k) * (Math.sin(t * 2.2 - k * 0.9 + sp.ph) + 1.2 * o.w0);
        });
      });
    });

    S.flowers.forEach(function (F) {
      F.petals.forEach(function (sp) {
        var swing = ws * (0.05 * Math.sin(t * 1.7 + sp.ph) + 0.045 * F.w0);
        drawSprite(target, sp, F.x + F.dx, F.y + F.dy, F.rot + sp.a + swing, function (k) {
          return ws * (0.012 + 0.006 * k) * (Math.sin(t * 2.2 - k * 0.9 + sp.ph) + 1.2 * F.w0);
        });
      });
      drawStamens(target, F, t, ws);
    });
  }

  function jigsawEdge(g, x0, y0, x1, y1, dir) {
    if (!dir) { g.lineTo(x1, y1); return; }
    var dx = x1 - x0, dy = y1 - y0, L = Math.hypot(dx, dy);
    var tx = dx / L, ty = dy / L, nx = ty * dir, ny = -tx * dir;
    function px(u, v) { return x0 + dx * u + nx * L * v; }
    function py(u, v) { return y0 + dy * u + ny * L * v; }
    g.lineTo(px(0.36, 0), py(0.36, 0));
    g.bezierCurveTo(px(0.41, 0), py(0.41, 0), px(0.35, 0.21), py(0.35, 0.21), px(0.50, 0.21), py(0.50, 0.21));
    g.bezierCurveTo(px(0.65, 0.21), py(0.65, 0.21), px(0.59, 0), py(0.59, 0), px(0.64, 0), py(0.64, 0));
    g.lineTo(x1, y1);
  }
  function traceJigsaw(g, x, y, w, h, top, right, bottom, left) {
    g.beginPath();
    g.moveTo(x, y);
    jigsawEdge(g, x, y, x + w, y, top);
    jigsawEdge(g, x + w, y, x + w, y + h, right);
    jigsawEdge(g, x + w, y + h, x, y + h, bottom);
    jigsawEdge(g, x, y + h, x, y, left);
    g.closePath();
  }
  function buildPuzzle(S) {
    var snap = document.createElement('canvas');
    snap.width = Math.max(1, Math.round(W * dpr));
    snap.height = Math.max(1, Math.round(H * dpr));
    var sctx = snap.getContext('2d');
    sctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    renderSceneTo(sctx, S, 0, 0);

    var COLS = 5, ROWS = 7;
    var cw = W / COLS, ch = H / ROWS;
    var pad = Math.max(cw, ch) * 0.26;
    var pzRnd = rng32(seed * 509 + 31);
    var vEdges = [], hEdges = [], r, c;
    for (r = 0; r < ROWS; r++) {
      vEdges[r] = [];
      for (c = 0; c < COLS - 1; c++) vEdges[r][c] = pzRnd() < 0.5 ? 1 : -1;
    }
    for (r = 0; r < ROWS - 1; r++) {
      hEdges[r] = [];
      for (c = 0; c < COLS; c++) hEdges[r][c] = pzRnd() < 0.5 ? 1 : -1;
    }

    var imgData = null;
    try { imgData = sctx.getImageData(0, 0, snap.width, snap.height); } catch (e) {}
    function hasPixels(x0, y0, x1, y1) {
      if (!imgData) return true;
      var ix0 = Math.max(0, Math.floor(x0 * dpr)), iy0 = Math.max(0, Math.floor(y0 * dpr));
      var ix1 = Math.min(snap.width - 1, Math.ceil(x1 * dpr)), iy1 = Math.min(snap.height - 1, Math.ceil(y1 * dpr));
      var d = imgData.data, sw = snap.width, step = Math.max(2, Math.round(3 * dpr));
      for (var yy = iy0; yy <= iy1; yy += step) {
        for (var xx = ix0; xx <= ix1; xx += step) {
          if (d[(yy * sw + xx) * 4 + 3] > 14) return true;
        }
      }
      return false;
    }

    var pieces = [];
    for (r = 0; r < ROWS; r++) {
      for (c = 0; c < COLS; c++) {
        var x = c * cw, y = r * ch;
        if (!hasPixels(x - pad * 0.6, y - pad * 0.6, x + cw + pad * 0.6, y + ch + pad * 0.6)) continue;
        var top = r === 0 ? 0 : -hEdges[r - 1][c];
        var right = c === COLS - 1 ? 0 : vEdges[r][c];
        var bottom = r === ROWS - 1 ? 0 : hEdges[r][c];
        var left = c === 0 ? 0 : -vEdges[r][c - 1];

        var pw = cw + 2 * pad, ph = ch + 2 * pad;
        var pc = document.createElement('canvas');
        pc.width = Math.max(1, Math.round(pw * dpr));
        pc.height = Math.max(1, Math.round(ph * dpr));
        var pctx = pc.getContext('2d');
        pctx.setTransform(dpr, 0, 0, dpr, pad * dpr, pad * dpr);

        pctx.save();
        traceJigsaw(pctx, 0, 0, cw, ch, top, right, bottom, left);
        pctx.clip();
        var sx = Math.max(0, x - pad), sy = Math.max(0, y - pad);
        var sx2 = Math.min(W, x + cw + pad), sy2 = Math.min(H, y + ch + pad);
        var sdx = Math.max(0, Math.floor(sx * dpr)), sdy = Math.max(0, Math.floor(sy * dpr));
        var sdx2 = Math.min(snap.width, Math.ceil(sx2 * dpr)), sdy2 = Math.min(snap.height, Math.ceil(sy2 * dpr));
        var sdw = sdx2 - sdx, sdh = sdy2 - sdy;
        if (sdw > 0 && sdh > 0) {
          pctx.drawImage(snap, sdx, sdy, sdw, sdh, sdx / dpr - x, sdy / dpr - y, sdw / dpr, sdh / dpr);
        }
        pctx.restore();

        // Crisp jigsaw edge highlight
        pctx.save();
        traceJigsaw(pctx, 0, 0, cw, ch, top, right, bottom, left);
        pctx.strokeStyle = 'rgba(255, 220, 240, 0.45)';
        pctx.lineWidth = 1.4;
        pctx.stroke();
        pctx.restore();

        var cx = x + cw * 0.5, cy = y + ch * 0.5;
        var margin = Math.max(cw, ch) * 0.55;
        var minX = -OX + margin, maxX = VW - OX - margin;
        var minY = -OY + margin, maxY = VH - OY - margin;
        if (maxX < minX) { minX = 0.1 * W; maxX = 0.9 * W; }
        if (maxY < minY) { minY = 0.1 * H; maxY = 0.9 * H; }
        var sx0 = minX + pzRnd() * (maxX - minX);
        var sy0 = minY + pzRnd() * (maxY - minY);
        pieces.push({
          cv: pc, pw: pw, ph: ph, pad: pad,
          cx: cx, cy: cy,
          ox: sx0 - cx, oy: sy0 - cy,
          rot: (pzRnd() - 0.5) * 1.45,
          sc: 0.78 + pzRnd() * 0.22,
          ph0: pzRnd() * 6.283,
          dist: Math.hypot(cx - W * 0.5, cy - H * 0.85)
        });
      }
    }
    pieces.sort(function (a, b) { return a.dist - b.dist; });
    for (var i = 0; i < pieces.length; i++) {
      pieces[i].delay = 0.18 + i * 0.055;
      pieces[i].dur = 1.05;
    }
    var lastEnd = pieces.length ? pieces[pieces.length - 1].delay + pieces[pieces.length - 1].dur : 0;
    return { pieces: pieces, cw: cw, ch: ch, end: lastEnd };
  }
  function setDisp(o, t, ws) {
    var w0 = wind(t, o.x, o.y);
    o.w0 = w0;
    o.dx = ws * w0 * o.mdx * W;
    o.dy = ws * w0 * o.mdy * W + Math.sin(t * 0.9 + o.ph) * 0.003 * W * ws;
    o.rot = ws * (0.03 * w0 + (o.pend ? 0.04 * Math.sin(t * 1.3 + o.ph) : 0.012 * Math.sin(t * 1.1 + o.ph)));
  }

  function drawBg() {
    if (!bgCv || !bgCtx) return;
    var r = bgCv.getBoundingClientRect();
    var vw = r.width, vh = r.height;
    if (!vw || !vh) return;
    var bdpr = Math.min(window.devicePixelRatio || 1, 2);
    bgCv.width = Math.max(1, Math.round(vw * bdpr));
    bgCv.height = Math.max(1, Math.round(vh * bdpr));
    var g = bgCtx;
    g.setTransform(bdpr, 0, 0, bdpr, 0, 0);

    g.fillStyle = '#030204';
    g.fillRect(0, 0, vw, vh);

    // Dark plum-to-black radial gradient across the whole viewport
    var baseGrad = g.createRadialGradient(vw * 0.5, vh * 0.48, 0, vw * 0.5, vh * 0.48, Math.max(vw, vh) * 0.72);
    baseGrad.addColorStop(0, 'rgba(34, 11, 40, 0.94)');
    baseGrad.addColorStop(0.55, 'rgba(18, 6, 24, 0.75)');
    baseGrad.addColorStop(1, 'rgba(3, 2, 4, 0)');
    g.fillStyle = baseGrad;
    g.fillRect(0, 0, vw, vh);

    // Soft magenta, violet, and green glows anchored around the centered 3:4 flower area
    var fw = Math.min(vw, vh * 0.75), fh = fw * 4 / 3;
    var ox = (vw - fw) * 0.5, oy = (vh - fh) * 0.5;
    function glow(cx, cy, rad, col, alpha) {
      var rg = g.createRadialGradient(cx, cy, 0, cx, cy, rad);
      rg.addColorStop(0, 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',' + alpha + ')');
      rg.addColorStop(0.5, 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',' + (alpha * 0.35).toFixed(3) + ')');
      rg.addColorStop(1, 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',0)');
      g.fillStyle = rg;
      g.fillRect(0, 0, vw, vh);
    }
    glow(ox + fw * 0.34, oy + fh * 0.30, Math.max(fw * 0.65, vw * 0.35), [130, 26, 118], 0.14);
    glow(ox + fw * 0.68, oy + fh * 0.50, Math.max(fw * 0.62, vw * 0.34), [156, 24, 98], 0.12);
    glow(ox + fw * 0.34, oy + fh * 0.74, Math.max(fw * 0.58, vw * 0.32), [118, 22, 92], 0.11);
    glow(ox + fw * 0.60, oy + fh * 0.18, Math.max(fw * 0.44, vw * 0.24), [44, 116, 46], 0.08);
    glow(ox + fw * 0.56, oy + fh * 0.78, Math.max(fw * 0.50, vw * 0.28), [42, 114, 48], 0.09);

    // 28 faint bokeh circles distributed across the whole viewport
    var rnd = rng32(seed * 313 + 97);
    var bokehCols = [
      [172, 64, 148],
      [130, 74, 170],
      [204, 118, 152],
      [92, 152, 82],
      [146, 118, 162]
    ];
    var unit = Math.min(vw, vh);
    for (var i = 0; i < 28; i++) {
      var bx = rnd() * vw, by = rnd() * vh;
      var br = (0.014 + Math.pow(rnd(), 1.5) * 0.056) * unit;
      var col = bokehCols[Math.floor(rnd() * bokehCols.length)];
      var al = 0.022 + rnd() * 0.052;
      var rg = g.createRadialGradient(bx, by, 0, bx, by, br);
      rg.addColorStop(0, 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',' + (al * 0.72).toFixed(3) + ')');
      rg.addColorStop(0.76, 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',' + al.toFixed(3) + ')');
      rg.addColorStop(1, 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',0)');
      g.fillStyle = rg;
      g.beginPath(); g.arc(bx, by, br, 0, 6.283); g.fill();
      if (rnd() < 0.45) {
        g.strokeStyle = 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',' + (al * 0.55).toFixed(3) + ')';
        g.lineWidth = 0.8;
        g.beginPath(); g.arc(bx, by, br * 0.88, 0, 6.283); g.stroke();
      }
    }

    // Subtle vignette fading smoothly toward #030204 at the viewport edges
    var vig = g.createRadialGradient(vw * 0.5, vh * 0.5, unit * 0.34, vw * 0.5, vh * 0.5, Math.hypot(vw * 0.52, vh * 0.52));
    vig.addColorStop(0, 'rgba(3, 2, 4, 0)');
    vig.addColorStop(0.72, 'rgba(3, 2, 4, 0.35)');
    vig.addColorStop(1, 'rgba(3, 2, 4, 0.88)');
    g.fillStyle = vig;
    g.fillRect(0, 0, vw, vh);
  }

  function render(ts) {
    var t = ts / 1000, S = scene;
    if (!S) return;
    if (!introStart) introStart = ts;
    var elapsed = reduce ? 999 : Math.max(0, (ts - introStart) / 1000);
    var pzEnd = puzzle ? puzzle.end : 0;

    if (!introShown && elapsed >= Math.max(1.8, pzEnd - 0.35)) {
      introShown = true;
      if (loveEl) loveEl.classList.add('show');
    }

    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, VW, VH);
    ctx.save();
    ctx.translate(OX, OY);

    if (puzzle && elapsed < pzEnd + 0.35) {
      // Phase 1: visible scattered jigsaw puzzle pieces assembling into the flower
      var cw = puzzle.cw, ch = puzzle.ch;
      var fadeLive = sstep(pzEnd - 0.15, pzEnd + 0.30, elapsed);
      if (fadeLive > 0.01) {
        ctx.save();
        ctx.globalAlpha = fadeLive;
        renderSceneTo(ctx, S, t, 0);
        ctx.restore();
      }
      ctx.save();
      ctx.globalAlpha = 1 - fadeLive;
      var pieces = puzzle.pieces;
      for (var i = 0; i < pieces.length; i++) {
        var p = pieces[i];
        var raw = clamp01((elapsed - p.delay) / p.dur);
        var ep = easePuzzle(raw), rem = 1 - ep;
        var drift = (1 - sstep(0, 0.35, raw)) * 8;
        var dx = p.ox * rem + Math.sin(elapsed * 2.1 + p.ph0) * drift;
        var dy = p.oy * rem + Math.cos(elapsed * 1.8 + p.ph0) * drift;
        var rot = p.rot * rem;
        var sc = p.sc + (1 - p.sc) * ep;
        ctx.save();
        ctx.translate(p.cx + dx, p.cy + dy);
        ctx.rotate(rot);
        ctx.scale(sc, sc);
        ctx.drawImage(p.cv, -cw * 0.5 - p.pad, -ch * 0.5 - p.pad, p.pw, p.ph);
        ctx.restore();
      }
      ctx.restore();
    } else {
      // Phase 2: live wind-swaying flower loop forever, smoothly ramping wind after puzzle lock
      var wRamp = reduce ? 0 : sstep(pzEnd + 0.20, pzEnd + 0.85, elapsed);
      renderSceneTo(ctx, S, t, WIND_STRENGTH * wRamp);
    }

    ctx.restore();
  }

  function loop(ts) { render(ts); raf = requestAnimationFrame(loop); }

  function build() {
    cancelAnimationFrame(raf);
    var r = cv.getBoundingClientRect();
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    VW = r.width; VH = r.height;
    W = Math.min(VW, VH * 0.75); H = W * 4 / 3;
    OX = (VW - W) * 0.5; OY = (VH - H) * 0.5;
    cv.width = Math.max(1, Math.round(VW * dpr)); cv.height = Math.max(1, Math.round(VH * dpr));
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, VW, VH);
    introStart = 0;
    introShown = false;
    puzzle = null;
    if (loveEl) loveEl.classList.toggle('show', reduce);
    clearTimeout(buildTimer);
    buildTimer = setTimeout(function () {
      scene = buildScene();
      if (!reduce) puzzle = buildPuzzle(scene);
      if (reduce) render(1500); else raf = requestAnimationFrame(loop);
    }, 30);
  }

  var lastW = 0, lastH = 0, rt = 0, lastBgW = 0, lastBgH = 0, bgt = 0;
  if (typeof ResizeObserver !== 'undefined') {
    new ResizeObserver(function () {
      var r = cv.getBoundingClientRect();
      var w = Math.round(r.width), h = Math.round(r.height);
      if (!w || !h || (w === lastW && h === lastH)) return;
      var first = lastW === 0; lastW = w; lastH = h;
      clearTimeout(rt);
      rt = setTimeout(build, first ? 0 : 200);
    }).observe(cv);
    if (bgCv) {
      new ResizeObserver(function () {
        var r = bgCv.getBoundingClientRect();
        var bw = Math.round(r.width), bh = Math.round(r.height);
        if (!bw || !bh || (bw === lastBgW && bh === lastBgH)) return;
        var first = lastBgW === 0; lastBgW = bw; lastBgH = bh;
        clearTimeout(bgt);
        bgt = setTimeout(drawBg, first ? 0 : 120);
      }).observe(bgCv);
    }
  } else {
    drawBg();
    build();
  }
})();
