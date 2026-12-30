/* 一起看烟花 · 2027
 * A self-contained canvas nightscape, particle fireworks engine and 39-second show.
 * Everything here is original and procedural; the only external file is the cue in music.mp3.
 */
(function () {
  'use strict';

  var TAU = Math.PI * 2;
  var SHOW_DURATION = 39.4;
  var FINALE_AT = 35.35;
  // The sparse single-stream interlude was removed: every moment now blooms.
  var RIBBON_START = 9999;
  var RIBBON_TRAVEL = 5.88;
  var YEAR = 2027;
  var BEIJING_OFFSET = 8 * 60;
  var AUDIO_PREVIEW_START = 0.0;

  var app = document.getElementById('app');
  var canvas = document.getElementById('stage');
  var ctx = canvas.getContext('2d', { alpha: false, desynchronized: true });
  var audio = document.getElementById('music');
  var startButton = document.getElementById('startButton');
  var replayButton = document.getElementById('replayButton');
  var muteButton = document.getElementById('muteButton');
  var blessingLine = document.getElementById('blessingLine');
  var blessingTimer = 0;
  var blessingIndex = 0;
  var QIAOYU_BLESSINGS = [
    '愿巧榆新岁常欢愉，年年皆胜意，眼里有星辰，心里有繁花。',
    '愿你被世界温柔以待，永远有底气做最真实、最闪亮的自己。',
    '愿所有美好如期而至，所有烦恼绕道而行，平安喜乐常伴左右。',
    '愿你笑得比烟花灿烂，过得比童话浪漫，钱包和快乐都鼓鼓的。',
    '愿你想去的地方都有人陪，想见的人都在身边，所念皆能如愿。',
    '愿你事业顺遂、财运爆棚、身体健康、烦恼清零，每天都闪闪发光。',
    '愿岁月偏爱巧榆，生活甜过奶茶，好运多过天上的星星。',
    '不管多少岁，愿你永远是被宠着、被偏爱的女孩，纯真又自由。',
    '新的一年，我们继续一起疯、一起笑、一起美，做彼此最坚定的后盾。',
    '愿你所求皆如愿，所行化坦途，所遇皆温柔，所念皆回响。',
    '愿你眼里有光，心中有爱，卡里有钱，身边有我，日子有盼头。',
    '巧榆，新年快乐！愿你明亮、自由、幸福，一辈子都有我陪着你。'
  ];
  var srStatus = document.getElementById('srStatus');

  var W = 1, H = 1, DPR = 1, U = 1, Q = 1, horizon = 1, lakeH = 1;
  var portrait = true;
  var coarse = false;
  var lightMode = false;
  var bgCanvas = document.createElement('canvas');
  var bg = bgCanvas.getContext('2d');
  var bgInviteCanvas = document.createElement('canvas');
  var bgShowCanvas = document.createElement('canvas');
  var rasterCastle = new Image();
  var rasterBackdrop = new Image();
  var rasterAssetsReady = false;
  var rasterLoaded = 0;
  var state = 'invite';
  var rafId = 0;
  var startPerf = 0;
  var lastFramePerf = 0;
  var lastShowTime = 0;
  var manualTime = null;
  var finalShown = false;
  var resizeTimer = 0;
  var audioEndedHandler = null;
  var stars = [];
  var lights = [];
  var castleWindows = [];
  var ridgeLayers = [];

  // ---------------------------------------------------------------------------
  // Small maths helpers and deterministic randomness
  // ---------------------------------------------------------------------------
  function clamp(v, a, b) { return v < a ? a : v > b ? b : v; }
  function lerp(a, b, t) { return a + (b - a) * t; }
  function smooth(t) { t = clamp(t, 0, 1); return t * t * (3 - 2 * t); }
  function easeOutCubic(t) { t = 1 - clamp(t, 0, 1); return 1 - t * t * t; }
  function easeOutQuint(t) { t = 1 - clamp(t, 0, 1); return 1 - t * t * t * t * t; }
  function easeInOutCubic(t) {
    t = clamp(t, 0, 1);
    return t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2;
  }
  function easeInOutSine(t) { return -(Math.cos(Math.PI * clamp(t, 0, 1)) - 1) / 2; }
  function mulberry32(a) {
    return function () {
      a |= 0; a = a + 0x6D2B79F5 | 0;
      var t = Math.imul(a ^ a >>> 15, 1 | a);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }

  var engineRng = mulberry32(20270101);
  function rnd() { return engineRng(); }
  function rr(a, b) { return a + (b - a) * engineRng(); }
  function gaussian() {
    var u = 0, v = 0;
    while (u === 0) u = engineRng();
    while (v === 0) v = engineRng();
    return Math.sqrt(-2 * Math.log(u)) * Math.cos(TAU * v);
  }
  function pick(list) { return list[Math.floor(engineRng() * list.length) % list.length]; }
  function rgbCss(c) { return 'rgb(' + c[0] + ',' + c[1] + ',' + c[2] + ')'; }

  // ---------------------------------------------------------------------------
  // Colour, glow sprites and the pre-painted night landscape
  // ---------------------------------------------------------------------------
  var C = {
    gold: [255, 196, 94], champagne: [255, 224, 157], ivory: [255, 246, 222],
    rose: [255, 91, 167], pink: [255, 137, 192], hot: [255, 55, 143],
    red: [255, 103, 112], peach: [255, 162, 120],
    violet: [166, 111, 255], lavender: [205, 169, 255], royal: [113, 105, 255],
    blue: [93, 154, 255], sky: [127, 197, 255], cyan: [107, 230, 255],
    aqua: [117, 255, 224], mint: [150, 255, 192], lilac: [226, 167, 244],
    white: [255, 251, 239]
  };

  var spriteCache = new Map();
  function glowSprite(rgb) {
    var key = rgb[0] + ',' + rgb[1] + ',' + rgb[2];
    var cached = spriteCache.get(key);
    if (cached) return cached;
    var c = document.createElement('canvas');
    c.width = 64; c.height = 64;
    var g = c.getContext('2d');
    var grad = g.createRadialGradient(32, 32, 0, 32, 32, 32);
    grad.addColorStop(0, 'rgba(255,255,255,1)');
    grad.addColorStop(0.105, 'rgba(255,253,242,0.98)');
    grad.addColorStop(0.22, 'rgba(' + rgb[0] + ',' + rgb[1] + ',' + rgb[2] + ',0.94)');
    grad.addColorStop(0.43, 'rgba(' + rgb[0] + ',' + rgb[1] + ',' + rgb[2] + ',0.42)');
    grad.addColorStop(0.72, 'rgba(' + rgb[0] + ',' + rgb[1] + ',' + rgb[2] + ',0.10)');
    grad.addColorStop(1, 'rgba(' + rgb[0] + ',' + rgb[1] + ',' + rgb[2] + ',0)');
    g.fillStyle = grad;
    g.fillRect(0, 0, 64, 64);
    spriteCache.set(key, c);
    return c;
  }

  function ridgeAt(x, cfg) {
    var y = cfg.base || 0;
    for (var i = 0; i < cfg.peaks.length; i++) {
      var p = cfg.peaks[i];
      var d = (x - p.x * W) / (p.w * U);
      y += p.a * U * Math.exp(-d * d);
    }
    var jag = Math.sin(x * 0.039 + cfg.seed) * 0.42 + Math.sin(x * 0.083 + cfg.seed * 2.1) * 0.22 + Math.sin(x * 0.19 + cfg.seed * 0.63) * 0.09;
    return y + jag * cfg.jag * U;
  }

  // A moonlit storybook castle painted with gradients and vector paths.  Drawing it
  // once into its own transparent layer lets the lake mirror the whole silhouette.
  function drawCastleLayer(c) {
    castleWindows.length = 0;
    var cw = Math.min(W * 0.80, U * 0.755);
    var ch = cw * (portrait ? (H < 720 ? 0.475 : 0.545) : 0.55);
    // Portrait: the palace crowns the lake beneath the headline. Landscape: it
    // occupies the right-hand stage while the typography lives on the left.
    var cx = W * (portrait ? 0.5 : 0.705);
    var baseY = horizon + 2;
    var ground = baseY - ch * 0.025;

    function X(n) { return cx + n * cw; }
    function Y(n) { return ground - n * ch; }

    // Rocky rise below the walls.
    c.save();
    c.beginPath();
    c.moveTo(cx - cw * 0.62, horizon + 3);
    c.bezierCurveTo(cx - cw * 0.57, horizon - ch * 0.055, cx - cw * 0.47, ground - ch * 0.012, cx - cw * 0.32, ground + ch * 0.004);
    c.bezierCurveTo(cx - cw * 0.20, ground - ch * 0.032, cx - cw * 0.10, ground - ch * 0.044, cx, ground - ch * 0.046);
    c.bezierCurveTo(cx + cw * 0.10, ground - ch * 0.044, cx + cw * 0.20, ground - ch * 0.032, cx + cw * 0.32, ground + ch * 0.004);
    c.bezierCurveTo(cx + cw * 0.47, ground - ch * 0.012, cx + cw * 0.57, horizon - ch * 0.055, cx + cw * 0.62, horizon + 3);
    c.closePath();
    var hill = c.createLinearGradient(0, ground - ch * 0.06, 0, horizon + 3);
    hill.addColorStop(0, '#28203f');
    hill.addColorStop(0.38, '#17162d');
    hill.addColorStop(1, '#080a18');
    c.fillStyle = hill;
    c.fill();
    c.strokeStyle = 'rgba(203,163,244,0.19)';
    c.lineWidth = Math.max(0.8, U * 0.0014);
    c.stroke();
    c.restore();

    // Tiny storybook firs on either side of the hill.
    function fir(tx, base, h, tint) {
      c.save();
      c.fillStyle = tint;
      for (var tier = 0; tier < 3; tier++) {
        var top = base - h * (0.56 + tier * 0.18);
        var wide = h * (0.24 - tier * 0.044);
        c.beginPath();
        c.moveTo(tx, top);
        c.quadraticCurveTo(tx + wide * 0.25, top + h * 0.20, tx + wide, base - h * 0.08 * (2 - tier));
        c.lineTo(tx - wide, base - h * 0.08 * (2 - tier));
        c.quadraticCurveTo(tx - wide * 0.25, top + h * 0.20, tx, top);
        c.fill();
      }
      c.fillStyle = '#080a18';
      c.fillRect(tx - h * 0.025, base - h * 0.13, h * 0.05, h * 0.15);
      c.restore();
    }
    fir(cx - cw * 0.51, horizon - ch * 0.001, ch * 0.20, '#11152b');
    fir(cx - cw * 0.465, horizon - ch * 0.001, ch * 0.145, '#0c1024');
    fir(cx + cw * 0.47, horizon - ch * 0.001, ch * 0.16, '#0d1126');
    fir(cx + cw * 0.52, horizon - ch * 0.001, ch * 0.205, '#11152b');

    var rearPalette = {
      bodyTop: '#353663', bodyMid: '#594d82', bodyBottom: '#896b9e',
      roofLight: '#5685ce', roofMid: '#385da9', roofDark: '#20366f', trim: '#d8c2da'
    };
    var frontPalette = {
      bodyTop: '#635185', bodyMid: '#aa7ba6', bodyBottom: '#e6ac9f',
      roofLight: '#75b0eb', roofMid: '#4277c5', roofDark: '#29458f', trim: '#ffd9a5'
    };
    var nearPalette = {
      bodyTop: '#735e92', bodyMid: '#be8cab', bodyBottom: '#ffc9a0',
      roofLight: '#8ac5f4', roofMid: '#4f8bd5', roofDark: '#2c4d9c', trim: '#ffe2aa'
    };

    function drawTower(nx, wn, bodyN, tipN, pal, opts) {
      opts = opts || {};
      var x = X(nx), w = wn * cw;
      var topY = Y(bodyN), tipY = Y(tipN), bottom = ground + ch * 0.045;
      var roofH = topY - tipY;
      var overhang = w * (opts.overhang || 0.67);

      c.save();
      // Warm light from the lake catches the lower walls; roofs stay cool in moonlight.
      var body = c.createLinearGradient(0, topY, 0, bottom);
      body.addColorStop(0, pal.bodyTop);
      body.addColorStop(0.52, pal.bodyMid);
      body.addColorStop(1, pal.bodyBottom);
      c.fillStyle = body;
      c.fillRect(x - w / 2, topY, w, bottom - topY);
      var side = c.createLinearGradient(x - w / 2, 0, x + w / 2, 0);
      side.addColorStop(0, 'rgba(213,193,255,0.15)');
      side.addColorStop(0.24, 'rgba(213,193,255,0.025)');
      side.addColorStop(0.66, 'rgba(6,8,24,0.08)');
      side.addColorStop(1, 'rgba(4,6,20,0.32)');
      c.fillStyle = side;
      c.fillRect(x - w / 2, topY, w, bottom - topY);

      // A few stone courses and a carved balcony ring.
      c.strokeStyle = 'rgba(197,178,234,0.095)';
      c.lineWidth = Math.max(0.55, U * 0.0009);
      for (var band = 1; band <= 2; band++) {
        var by = topY + (bottom - topY) * band * 0.225;
        c.beginPath(); c.moveTo(x - w * 0.47, by); c.lineTo(x + w * 0.47, by); c.stroke();
      }
      c.fillStyle = pal.trim;
      c.globalAlpha = 0.30 + (opts.bright || 0) * 0.12;
      c.fillRect(x - w * 0.57, topY + roofH * 0.01, w * 1.14, Math.max(1.2, ch * 0.011));
      c.globalAlpha = 1;

      // Graceful concave fairytale spire.
      c.beginPath();
      c.moveTo(x - w / 2 - overhang * 0.15, topY + 1);
      c.quadraticCurveTo(x - w * 0.20, topY - roofH * 0.44, x, tipY);
      c.quadraticCurveTo(x + w * 0.20, topY - roofH * 0.44, x + w / 2 + overhang * 0.15, topY + 1);
      c.closePath();
      var roof = c.createLinearGradient(x - w * 0.62, topY - roofH, x + w * 0.62, topY);
      roof.addColorStop(0, pal.roofLight);
      roof.addColorStop(0.30, pal.roofMid);
      roof.addColorStop(0.68, pal.roofDark);
      roof.addColorStop(1, pal.roofDark);
      c.fillStyle = roof;
      c.fill();
      c.strokeStyle = 'rgba(202,190,255,0.33)';
      c.lineWidth = Math.max(0.65, U * 0.0011);
      c.beginPath();
      c.moveTo(x - w / 2 - overhang * 0.15, topY + 1);
      c.quadraticCurveTo(x - w * 0.20, topY - roofH * 0.44, x, tipY);
      c.stroke();
      c.strokeStyle = 'rgba(255,211,157,0.34)';
      c.beginPath(); c.moveTo(x - w * 0.57, topY + 1.3); c.lineTo(x + w * 0.57, topY + 1.3); c.stroke();

      // Needle finial with a tiny star-like bead of light.
      var needle = Math.max(3, ch * 0.035 * (opts.finial || 1));
      c.strokeStyle = 'rgba(226,207,255,0.72)';
      c.lineWidth = Math.max(0.65, U * 0.001);
      c.beginPath(); c.moveTo(x, tipY + 1); c.lineTo(x, tipY - needle); c.stroke();
      c.save();
      c.globalCompositeOperation = 'lighter';
      var beadR = Math.max(2.4, ch * (opts.bead || 0.009));
      var bead = c.createRadialGradient(x, tipY - needle, 0, x, tipY - needle, beadR * 3.5);
      bead.addColorStop(0, 'rgba(255,250,222,1)');
      bead.addColorStop(0.19, 'rgba(255,224,159,0.95)');
      bead.addColorStop(0.46, 'rgba(255,191,121,0.32)');
      bead.addColorStop(1, 'rgba(255,160,110,0)');
      c.fillStyle = bead;
      c.beginPath(); c.arc(x, tipY - needle, beadR * 3.5, 0, TAU); c.fill();
      c.restore();
      c.restore();
    }

    function drawWavingFlag(x, y, w, h, color, accent) {
      c.save();
      c.strokeStyle = 'rgba(237,219,255,0.68)';
      c.lineWidth = Math.max(0.65, U * 0.001);
      c.beginPath(); c.moveTo(x, y + h * 0.15); c.lineTo(x, y - h * 1.05); c.stroke();
      c.beginPath();
      c.moveTo(x + 0.4, y - h * 1.02);
      c.bezierCurveTo(x + w * 0.28, y - h * 1.23, x + w * 0.56, y - h * 0.82, x + w, y - h * 0.94);
      c.lineTo(x + w * 0.78, y - h * 0.58);
      c.lineTo(x + w, y - h * 0.25);
      c.bezierCurveTo(x + w * 0.57, y - h * 0.38, x + w * 0.32, y - h * 0.07, x + 0.4, y - h * 0.27);
      c.closePath();
      c.fillStyle = color;
      c.fill();
      c.strokeStyle = accent;
      c.lineWidth = Math.max(0.5, U * 0.0008);
      c.stroke();
      c.restore();
    }

    // Arch-topped windows, warm as candlelight.  Their positions are also kept for
    // the light twinkle in drawShore().
    function archWindow(wx, level, ww, hh, intensity, tint) {
      var top = Y(level) - hh * 0.25;
      var rgb = tint || [255, 211, 132];
      c.save();
      c.shadowColor = 'rgba(' + rgb[0] + ',' + rgb[1] + ',' + rgb[2] + ',0.92)';
      c.shadowBlur = U * (0.010 + intensity * 0.013);
      var glass = c.createLinearGradient(0, top, 0, top + hh);
      glass.addColorStop(0, 'rgba(255,247,207,' + (0.68 + intensity * 0.30) + ')');
      glass.addColorStop(0.48, 'rgba(' + rgb[0] + ',' + rgb[1] + ',' + rgb[2] + ',' + (0.65 + intensity * 0.32) + ')');
      glass.addColorStop(1, 'rgba(255,161,87,' + (0.54 + intensity * 0.28) + ')');
      c.fillStyle = glass;
      c.beginPath();
      c.moveTo(wx - ww / 2, top + hh);
      c.lineTo(wx - ww / 2, top + ww * 0.56);
      c.quadraticCurveTo(wx - ww / 2, top + ww * 0.13, wx, top);
      c.quadraticCurveTo(wx + ww / 2, top + ww * 0.13, wx + ww / 2, top + ww * 0.56);
      c.lineTo(wx + ww / 2, top + hh);
      c.closePath();
      c.fill();
      c.restore();
      var k = castleWindows.length;
      castleWindows.push({
        x: wx, y: top + hh * 0.48, w: ww, h: hh, rgb: rgb,
        phase: k * 1.6180339, speed: 1.15 + (k % 9) * 0.17, alpha: 0.22 + intensity * 0.27
      });
    }

    function windowRow(nx, wn, bodyN, tipN, pal, opts) {
      var x = X(nx), w = wn * cw, h = ch * (opts.h || 0.070), ww = w * (opts.ww || 0.24);
      var levels = opts.levels || [];
      for (var i = 0; i < levels.length; i++) {
        var lit = (i + (opts.offset || 0)) % 4 !== (opts.dark || 3);
        var k = lit ? (opts.intensity || 0.76) : 0.30;
        archWindow(x, levels[i], ww, h, k, (i + (opts.offset || 0)) % 6 === 0 ? [255, 222, 166] : [255, 205, 124]);
      }
    }

    function curtainWall(x1n, x2n, topN, pal, toothN) {
      var x1 = X(x1n), x2 = X(x2n), topY = Y(topN), bottom = ground + ch * 0.052;
      var toothH = ch * (toothN || 0.030);
      var count = Math.max(3, Math.round((x2 - x1) / Math.max(5, cw * 0.050)));
      var period = (x2 - x1) / count, merlon = period * 0.56;
      c.save();
      var g = c.createLinearGradient(0, topY - toothH, 0, bottom);
      g.addColorStop(0, pal.bodyTop);
      g.addColorStop(0.52, pal.bodyMid);
      g.addColorStop(1, pal.bodyBottom);
      c.fillStyle = g;
      c.beginPath();
      c.moveTo(x1, bottom); c.lineTo(x1, topY);
      for (var i = 0; i < count; i++) {
        var sx = x1 + i * period;
        c.lineTo(sx, topY - toothH);
        c.lineTo(sx + merlon, topY - toothH);
        c.lineTo(sx + merlon, topY);
      }
      c.lineTo(x2, topY); c.lineTo(x2, bottom); c.closePath(); c.fill();
      var sheen = c.createLinearGradient(x1, 0, x2, 0);
      sheen.addColorStop(0, 'rgba(216,197,255,0.14)');
      sheen.addColorStop(0.5, 'rgba(216,197,255,0)');
      sheen.addColorStop(1, 'rgba(5,7,23,0.22)');
      c.fillStyle = sheen; c.fillRect(x1, topY - toothH, x2 - x1, bottom - topY + toothH);
      c.restore();
    }

    // ---------- build from the furthest silhouettes forward ----------
    drawTower(-0.078, 0.047, 0.57, 0.935, rearPalette, { finial: 0.75, bead: 0.006, bright: 0.1 });
    windowRow(-0.078, 0.047, 0.57, 0.935, rearPalette, { levels: [0.52, 0.414, 0.31, 0.20, 0.095], h: 0.058, ww: 0.22, intensity: 0.57, offset: 1 });
    drawTower(0.078, 0.047, 0.57, 0.935, rearPalette, { finial: 0.75, bead: 0.006, bright: 0.1 });
    windowRow(0.078, 0.047, 0.57, 0.935, rearPalette, { levels: [0.52, 0.414, 0.31, 0.20, 0.095], h: 0.058, ww: 0.22, intensity: 0.49, offset: 2 });
    drawTower(-0.235, 0.052, 0.49, 0.805, rearPalette, { finial: 0.8, bead: 0.006, bright: 0.16 });
    windowRow(-0.235, 0.052, 0.49, 0.805, rearPalette, { levels: [0.444, 0.341, 0.238, 0.132], h: 0.059, ww: 0.225, intensity: 0.62, offset: 0 });
    drawTower(0.235, 0.052, 0.49, 0.805, rearPalette, { finial: 0.8, bead: 0.006, bright: 0.16 });
    windowRow(0.235, 0.052, 0.49, 0.805, rearPalette, { levels: [0.444, 0.341, 0.238, 0.132], h: 0.059, ww: 0.225, intensity: 0.61, offset: 2 });

    // Outer curtain walls give the palace a broad, grounded base.
    curtainWall(-0.426, -0.205, 0.285, frontPalette, 0.030);
    curtainWall(0.205, 0.426, 0.285, frontPalette, 0.030);
    curtainWall(-0.308, 0.308, 0.386, frontPalette, 0.029);

    // Rows of lancet windows on the curtain walls.
    var wingLights = [[-0.385, 0.236, 0.70], [-0.356, 0.246, 0.46], [-0.36, 0.142, 0.57],
                      [0.385, 0.236, 0.70], [0.356, 0.246, 0.46], [0.36, 0.142, 0.57],
                      [-0.29, 0.345, 0.67], [0.29, 0.345, 0.67]];
    for (var wi = 0; wi < wingLights.length; wi++) {
      var wl = wingLights[wi];
      archWindow(X(wl[0]), wl[1], cw * 0.017, ch * 0.074, wl[2], [255, 209, 132]);
      if (Math.abs(wl[0]) < 0.32) archWindow(X(wl[0]), wl[1] - 0.099, cw * 0.016, ch * 0.065, wl[2] * 0.78, [255, 218, 151]);
    }

    // Grand hall behind the main towers.
    curtainWall(-0.147, 0.147, 0.505, nearPalette, 0.031);
    archWindow(X(-0.086), 0.457, cw * 0.026, ch * 0.112, 0.92, [255, 214, 137]);
    archWindow(X(0.086), 0.457, cw * 0.026, ch * 0.112, 0.92, [255, 214, 137]);
    // Decorative rose-window tracery on the lower flanks of the grand hall.
    for (var sideSign = -1; sideSign <= 1; sideSign += 2) {
      var rx = X(sideSign * 0.086), ry = Y(0.437), rr = cw * 0.012;
      c.save();
      c.strokeStyle = 'rgba(255,220,169,0.58)';
      c.lineWidth = Math.max(0.8, cw * 0.0026);
      c.beginPath(); c.arc(rx, ry, rr, 0, TAU); c.stroke();
      c.beginPath(); c.moveTo(rx - rr, ry); c.lineTo(rx + rr, ry); c.moveTo(rx, ry - rr); c.lineTo(rx, ry + rr); c.stroke();
      c.restore();
    }

    // Front towers from outside to centre.
    drawTower(-0.405, 0.054, 0.355, 0.605, nearPalette, { finial: 0.82, bead: 0.0065, bright: 0.34 });
    windowRow(-0.405, 0.054, 0.355, 0.605, nearPalette, { levels: [0.318, 0.226, 0.129, 0.068], h: 0.062, ww: 0.23, intensity: 0.74, offset: 1 });
    drawTower(0.405, 0.054, 0.355, 0.605, nearPalette, { finial: 0.82, bead: 0.0065, bright: 0.34 });
    windowRow(0.405, 0.054, 0.355, 0.605, nearPalette, { levels: [0.318, 0.226, 0.129, 0.068], h: 0.062, ww: 0.23, intensity: 0.76, offset: 2 });

    drawTower(-0.30, 0.066, 0.456, 0.785, frontPalette, { finial: 0.94, bead: 0.008, bright: 0.54 });
    windowRow(-0.30, 0.066, 0.456, 0.785, frontPalette, { levels: [0.416, 0.319, 0.213, 0.112], h: 0.066, ww: 0.24, intensity: 0.85, offset: 0 });
    drawWavingFlag(X(-0.30), Y(0.785) - ch * 0.027, cw * 0.032, ch * 0.033, 'rgba(255,159,190,0.88)', 'rgba(255,222,180,0.78)');
    drawTower(0.30, 0.066, 0.456, 0.785, frontPalette, { finial: 0.94, bead: 0.008, bright: 0.54 });
    windowRow(0.30, 0.066, 0.456, 0.785, frontPalette, { levels: [0.416, 0.319, 0.213, 0.112], h: 0.066, ww: 0.24, intensity: 0.86, offset: 1 });
    drawWavingFlag(X(0.30), Y(0.785) - ch * 0.027, cw * 0.030, ch * 0.031, 'rgba(255,214,137,0.9)', 'rgba(255,232,188,0.82)');

    drawTower(-0.155, 0.083, 0.556, 0.895, nearPalette, { finial: 1.0, bead: 0.009, bright: 0.68 });
    windowRow(-0.155, 0.083, 0.556, 0.895, nearPalette, { levels: [0.510, 0.407, 0.297, 0.176, 0.081], h: 0.073, ww: 0.235, intensity: 0.94, offset: 1, dark: 5 });
    drawWavingFlag(X(-0.155), Y(0.895) - ch * 0.032, cw * 0.037, ch * 0.034, 'rgba(255,185,119,0.92)', 'rgba(255,231,188,0.82)');
    drawTower(0.155, 0.083, 0.556, 0.895, nearPalette, { finial: 1.0, bead: 0.009, bright: 0.68 });
    windowRow(0.155, 0.083, 0.556, 0.895, nearPalette, { levels: [0.510, 0.407, 0.297, 0.176, 0.081], h: 0.073, ww: 0.235, intensity: 0.94, offset: 2, dark: 5 });
    drawWavingFlag(X(0.155), Y(0.895) - ch * 0.032, cw * 0.035, ch * 0.032, 'rgba(255,143,186,0.92)', 'rgba(255,224,188,0.82)');

    // Hero central keep and its taller crown.
    drawTower(0, 0.108, 0.648, 1.065, nearPalette, { finial: 1.35, bead: 0.012, bright: 0.86, overhang: 0.61 });
    windowRow(0, 0.108, 0.648, 1.065, nearPalette, { levels: [0.598, 0.506, 0.401, 0.288, 0.168], h: 0.080, ww: 0.225, intensity: 1.0, offset: 0, dark: 9 });
    // Tiny balcony balustrade beneath the central lancets.
    c.save();
    c.strokeStyle = 'rgba(255,217,172,0.34)';
    c.lineWidth = Math.max(0.7, U * 0.0012);
    c.beginPath(); c.moveTo(X(-0.065), Y(0.305)); c.lineTo(X(0.065), Y(0.305)); c.stroke();
    for (var bi = -4; bi <= 4; bi++) {
      c.beginPath(); c.moveTo(X(bi * 0.014), Y(0.305)); c.lineTo(X(bi * 0.014), Y(0.288)); c.stroke();
    }
    c.restore();
    drawWavingFlag(X(0), Y(1.065) - ch * 0.041, cw * 0.052, ch * 0.042, 'rgba(255,211,131,0.94)', 'rgba(255,241,203,0.88)');

    // Grand illuminated doorway and a short moonlit stair.
    var doorW = cw * 0.069, doorTop = ground - ch * 0.194, doorBottom = ground + ch * 0.040;
    c.save();
    c.shadowColor = 'rgba(255,168,86,0.92)';
    c.shadowBlur = U * 0.031;
    var door = c.createLinearGradient(0, doorTop, 0, doorBottom);
    door.addColorStop(0, '#fff4bd');
    door.addColorStop(0.45, '#ffd07e');
    door.addColorStop(1, '#e78151');
    c.fillStyle = door;
    c.beginPath();
    c.moveTo(cx - doorW / 2, doorBottom);
    c.lineTo(cx - doorW / 2, doorTop + doorW * 0.52);
    c.quadraticCurveTo(cx - doorW / 2, doorTop + doorW * 0.13, cx, doorTop);
    c.quadraticCurveTo(cx + doorW / 2, doorTop + doorW * 0.13, cx + doorW / 2, doorTop + doorW * 0.52);
    c.lineTo(cx + doorW / 2, doorBottom);
    c.closePath(); c.fill();
    c.restore();
    c.save();
    c.strokeStyle = 'rgba(255,225,169,0.57)';
    c.lineWidth = Math.max(0.9, cw * 0.003);
    c.beginPath(); c.moveTo(cx, doorTop + cw * 0.016); c.lineTo(cx, doorBottom); c.stroke();
    c.beginPath(); c.moveTo(cx - doorW * 0.33, doorTop + doorW * 0.58); c.lineTo(cx + doorW * 0.33, doorTop + doorW * 0.58); c.stroke();
    c.restore();
    // Stair treads fade into the shore.
    for (var st = 0; st < 3; st++) {
      var sw = doorW * (1.22 + st * 0.18), sy = doorBottom + ch * (0.010 + st * 0.010);
      c.fillStyle = 'rgba(92,73,111,' + (0.64 - st * 0.15) + ')';
      c.beginPath(); c.ellipse(cx, sy, sw * 0.5, ch * 0.010, 0, 0, TAU); c.fill();
    }

    // A soft aurora-like glow hugging the rooftops, kept behind the solid towers.
    c.save();
    c.globalCompositeOperation = 'lighter';
    var halo = c.createRadialGradient(cx, ground - ch * 0.35, ch * 0.02, cx, ground - ch * 0.35, cw * 0.58);
    halo.addColorStop(0, 'rgba(255,169,143,0.09)');
    halo.addColorStop(0.46, 'rgba(170,124,231,0.055)');
    halo.addColorStop(1, 'rgba(111,108,242,0)');
    c.fillStyle = halo;
    c.beginPath(); c.ellipse(cx, ground - ch * 0.34, cw * 0.59, ch * 0.64, 0, 0, TAU); c.fill();
    c.restore();
  }

  function buildBackground() {
    bgCanvas.width = canvas.width;
    bgCanvas.height = canvas.height;
    bg.setTransform(DPR, 0, 0, DPR, 0, 0);
    bg.clearRect(0, 0, W, H);
    var sceneRng = mulberry32(12272027);

    // Deep midnight sky, with restrained indigo, plum and blue air near the lake.
    var sky = bg.createLinearGradient(0, 0, 0, horizon);
    sky.addColorStop(0, '#02030a');
    sky.addColorStop(0.34, '#050716');
    sky.addColorStop(0.68, '#0a0d24');
    sky.addColorStop(0.91, '#15152e');
    sky.addColorStop(1, '#201b36');
    bg.fillStyle = sky;
    bg.fillRect(0, 0, W, horizon + 2);

    bg.save();
    bg.globalCompositeOperation = 'screen';
    var neb1 = bg.createRadialGradient(W * 0.18, horizon * 0.88, 0, W * 0.18, horizon * 0.88, Math.max(W * 0.45, horizon * 0.55));
    neb1.addColorStop(0, 'rgba(100,65,143,0.19)');
    neb1.addColorStop(0.48, 'rgba(53,41,107,0.10)');
    neb1.addColorStop(1, 'rgba(13,17,45,0)');
    bg.fillStyle = neb1;
    bg.fillRect(0, 0, W, horizon);
    var neb2 = bg.createRadialGradient(W * 0.83, horizon * 0.9, 0, W * 0.83, horizon * 0.9, Math.max(W * 0.48, horizon * 0.55));
    neb2.addColorStop(0, 'rgba(49,95,165,0.19)');
    neb2.addColorStop(0.5, 'rgba(57,47,120,0.08)');
    neb2.addColorStop(1, 'rgba(8,14,37,0)');
    bg.fillStyle = neb2;
    bg.fillRect(0, 0, W, horizon);
    var mist = bg.createRadialGradient(W * 0.5, horizon * 0.95, 0, W * 0.5, horizon * 0.95, W * 0.55);
    mist.addColorStop(0, 'rgba(63,64,119,0.13)');
    mist.addColorStop(1, 'rgba(10,14,40,0)');
    bg.fillStyle = mist;
    bg.fillRect(0, horizon * 0.5, W, horizon * 0.5 + 2);
    bg.restore();

    // Fine stars.  A small subset is animated in the main loop.
    stars.length = 0;
    var starCount = Math.round(clamp(W * horizon / 6900, 75, 170));
    for (var i = 0; i < starCount; i++) {
      var sy = Math.pow(sceneRng(), 1.3) * horizon * 0.75;
      var bright = Math.pow(sceneRng(), 2.1);
      var star = {
        x: sceneRng() * W, y: sy,
        r: 0.35 + bright * 1.15,
        a: 0.18 + bright * 0.62,
        phase: sceneRng() * TAU, speed: 0.45 + sceneRng() * 1.6,
        twinkle: sceneRng() < 0.36,
        color: sceneRng() < 0.18 ? [205, 217, 255] : sceneRng() < 0.22 ? [255, 228, 190] : [240, 239, 255]
      };
      stars.push(star);
      if (!star.twinkle) {
        bg.fillStyle = 'rgba(' + star.color[0] + ',' + star.color[1] + ',' + star.color[2] + ',' + star.a + ')';
        bg.beginPath(); bg.arc(star.x, star.y, star.r, 0, TAU); bg.fill();
      } else if (bright > 0.46) {
        bg.fillStyle = 'rgba(' + star.color[0] + ',' + star.color[1] + ',' + star.color[2] + ',' + (star.a * 0.42) + ')';
        bg.beginPath(); bg.arc(star.x, star.y, star.r * 1.35, 0, TAU); bg.fill();
      }
    }

    // Soft violet hills recede behind the castle; they frame it without competing.
    ridgeLayers = [
      {
        seed: 1.7, jag: 0.006, top: '#232444', bottom: '#171932',
        peaks: [
          { x: 0.04, a: 0.024, w: 0.070 }, { x: 0.16, a: 0.032, w: 0.080 },
          { x: 0.30, a: 0.020, w: 0.065 }, { x: 0.47, a: 0.026, w: 0.075 },
          { x: 0.66, a: 0.019, w: 0.070 }, { x: 0.82, a: 0.033, w: 0.085 },
          { x: 0.98, a: 0.026, w: 0.080 }
        ]
      },
      {
        seed: 4.2, jag: 0.004, top: '#12152c', bottom: '#0a0d20',
        peaks: [
          { x: 0.02, a: 0.018, w: 0.080 }, { x: 0.14, a: 0.017, w: 0.080 },
          { x: 0.31, a: 0.012, w: 0.080 }, { x: 0.70, a: 0.013, w: 0.085 },
          { x: 0.86, a: 0.022, w: 0.085 }, { x: 0.99, a: 0.019, w: 0.090 }
        ]
      }
    ];

    for (var l = 0; l < ridgeLayers.length; l++) {
      var layer = ridgeLayers[l];
      var grad = bg.createLinearGradient(0, horizon - 0.115 * U, 0, horizon + 1);
      grad.addColorStop(0, layer.top);
      grad.addColorStop(1, layer.bottom);
      bg.fillStyle = grad;
      bg.beginPath();
      bg.moveTo(0, horizon + 1);
      var step = Math.max(1.25, W / 380);
      for (var x = 0; x <= W + step; x += step) {
        bg.lineTo(Math.min(W, x), horizon - ridgeAt(x, layer));
      }
      bg.lineTo(W, horizon + 1);
      bg.closePath();
      bg.fill();
    }

    // Low valley haze catches the colours of the falling sparks.
    var haze = bg.createLinearGradient(0, horizon - 0.10 * U, 0, horizon + 2);
    haze.addColorStop(0, 'rgba(116,108,168,0)');
    haze.addColorStop(0.82, 'rgba(126,111,156,0.065)');
    haze.addColorStop(1, 'rgba(204,158,117,0.13)');
    bg.fillStyle = haze;
    bg.fillRect(0, horizon - 0.10 * U, W, 0.10 * U + 2);

    // The castle is rendered to its own layer so the lake can hold its reflection.
    var castleLayer = document.createElement('canvas');
    castleLayer.width = bgCanvas.width;
    castleLayer.height = bgCanvas.height;
    var castleCtx = castleLayer.getContext('2d');
    castleCtx.setTransform(DPR, 0, 0, DPR, 0, 0);
    drawCastleLayer(castleCtx);
    bg.save();
    bg.globalCompositeOperation = 'source-over';
    bg.drawImage(castleLayer, 0, 0, W, H);
    bg.restore();

    // Lake: a dark mirror with very faint reflected hills and a near-black foreground.
    lakeH = H - horizon;
    var water = bg.createLinearGradient(0, horizon, 0, H);
    water.addColorStop(0, '#12152a');
    water.addColorStop(0.10, '#0c1022');
    water.addColorStop(0.42, '#070a17');
    water.addColorStop(1, '#02030a');
    bg.fillStyle = water;
    bg.fillRect(0, horizon, W, lakeH + 1);

    bg.save();
    bg.beginPath(); bg.rect(0, horizon, W, lakeH); bg.clip();
    bg.globalCompositeOperation = 'screen';
    // Only light belongs in the water: a soft blush-and-gold pool under the palace.
    // The solid architecture stays on land, so no inverted towers or flags appear.
    var palaceX = W * (portrait ? 0.5 : 0.705);
    var poolR = Math.min(W * 0.42, lakeH * 1.32);
    var palacePool = bg.createRadialGradient(palaceX, horizon + lakeH * 0.035, 0, palaceX, horizon + lakeH * 0.035, poolR);
    palacePool.addColorStop(0, 'rgba(255,205,177,0.165)');
    palacePool.addColorStop(0.30, 'rgba(241,161,191,0.092)');
    palacePool.addColorStop(0.62, 'rgba(139,157,239,0.045)');
    palacePool.addColorStop(1, 'rgba(64,87,169,0)');
    bg.fillStyle = palacePool;
    bg.fillRect(0, horizon, W, lakeH);
    bg.fillStyle = 'rgba(33,36,71,0.24)';
    bg.beginPath();
    bg.moveTo(0, horizon + 1);
    for (var rx = 0; rx <= W + step; rx += step) {
      var rh = ridgeAt(rx, ridgeLayers[0]) * 0.52;
      bg.lineTo(Math.min(W, rx), horizon + 2 + rh);
    }
    bg.lineTo(W, horizon + 1); bg.closePath(); bg.fill();
    bg.restore();

    // A barely visible horizon line keeps the water and mountains distinct.
    bg.fillStyle = 'rgba(237,179,113,0.11)';
    bg.fillRect(0, horizon - 0.4, W, 1.2);

    // Warm village lights strung along the far shore.
    lights.length = 0;
    var shadowRandom = mulberry32(98982027);
    var nLights = Math.round(clamp(W / 16.5, 25, 82));
    var warm = [[255, 198, 112], [255, 178, 94], [255, 224, 166], [255, 155, 107], [255, 213, 143]];
    var cool = [[193, 173, 255], [137, 221, 255], [255, 150, 196]];
    for (var li = 0; li < nLights; li++) {
      var fx = (li + 0.2 + shadowRandom() * 0.6) / nLights;
      // A few denser clusters make the shore feel inhabited rather than ruled.
      fx += Math.sin(fx * 18.2 + 0.7) * 0.008;
      var col = shadowRandom() < 0.10 ? cool[Math.floor(shadowRandom() * cool.length)] : warm[Math.floor(shadowRandom() * warm.length)];
      lights.push({
        x: clamp(fx * W, 1, W - 1), y: horizon - 0.7 + shadowRandom() * 2.1,
        r: 0.55 + shadowRandom() * 1.1, rgb: col,
        phase: shadowRandom() * TAU, speed: 1.2 + shadowRandom() * 3.1,
        len: (0.011 + shadowRandom() * 0.050) * H, drift: (shadowRandom() - 0.5) * 1.8,
        alpha: 0.42 + shadowRandom() * 0.34
      });
    }
  }

  function drawCoverImage(c, img, w, h, anchorTop) {
    var iw = img.naturalWidth || 432, ih = img.naturalHeight || 934;
    var sc = Math.max(w / iw, h / ih);
    var dw = iw * sc, dh = ih * sc;
    c.drawImage(img, (w - dw) * 0.5, anchorTop ? 0 : (h - dh) * 0.5, dw, dh);
  }

  function drawFeatheredArt(target, img, x, y, w, h, featherX, featherTop) {
    var layer = document.createElement('canvas');
    layer.width = target.canvas.width;
    layer.height = target.canvas.height;
    var t = layer.getContext('2d');
    t.setTransform(DPR, 0, 0, DPR, 0, 0);
    t.drawImage(img, x, y, w, h);
    t.globalCompositeOperation = 'destination-in';
    if (featherX > 0) {
      var gl = t.createLinearGradient(x, 0, x + featherX, 0);
      gl.addColorStop(0, 'rgba(0,0,0,0)'); gl.addColorStop(1, 'rgba(0,0,0,1)');
      t.fillStyle = gl; t.fillRect(0, 0, W, H);
      var gr = t.createLinearGradient(x + w - featherX, 0, x + w, 0);
      gr.addColorStop(0, 'rgba(0,0,0,1)'); gr.addColorStop(1, 'rgba(0,0,0,0)');
      t.fillStyle = gr; t.fillRect(0, 0, W, H);
    }
    if (featherTop > 0) {
      var gt = t.createLinearGradient(0, y, 0, y + featherTop);
      gt.addColorStop(0, 'rgba(0,0,0,0)'); gt.addColorStop(1, 'rgba(0,0,0,1)');
      t.fillStyle = gt; t.fillRect(0, 0, W, H);
    }
    target.save();
    target.setTransform(1, 0, 0, 1, 0, 0);
    target.drawImage(layer, 0, 0);
    target.restore();
  }

  function paintRasterBackground(target, mode) {
    target.width = canvas.width; target.height = canvas.height;
    var c = target.getContext('2d');
    c.setTransform(DPR, 0, 0, DPR, 0, 0);
    c.clearRect(0, 0, W, H);
    // Crisp blue-hour gradient only: no blurred bitmap is ever drawn.
    var night = c.createLinearGradient(0, 0, 0, H);
    night.addColorStop(0, '#040b1c');
    night.addColorStop(0.42, '#09172f');
    night.addColorStop(0.72, '#101b38');
    night.addColorStop(1, '#17152c');
    c.fillStyle = night; c.fillRect(0, 0, W, H);
    if (!portrait) {
      // Use the crisp star-only top of the same painting as a wide night sky.
      // No blur is introduced: only the original pixels are enlarged sharply.
      var skyScale = Math.max(W / 432, H / 270);
      var skyDW = 432 * skyScale, skyDH = 270 * skyScale;
      c.drawImage(rasterCastle, 0, 0, 432, 270, (W - skyDW) * 0.5, (H - skyDH) * 0.5, skyDW, skyDH);
      var readVeil = c.createLinearGradient(0, 0, W, 0);
      readVeil.addColorStop(0, 'rgba(3,9,25,0.50)');
      readVeil.addColorStop(0.45, 'rgba(3,10,27,0.24)');
      readVeil.addColorStop(1, 'rgba(3,10,27,0.05)');
      c.fillStyle = readVeil; c.fillRect(0, 0, W, H);
      // A restrained layer of crisp pin-point stars adds depth on the headline side.
      var starRng = mulberry32(20271231);
      for (var si = 0; si < 86; si++) {
        var sx = starRng() * W * 0.62, sy = Math.pow(starRng(), 1.2) * H * 0.82;
        var bright = Math.pow(starRng(), 2.7), sr = 0.4 + bright * 1.15;
        c.fillStyle = 'rgba(' + (starRng() < 0.3 ? '213,228,255' : '255,240,214') + ',' + (0.20 + bright * 0.62) + ')';
        c.beginPath(); c.arc(sx, sy, sr, 0, TAU); c.fill();
      }
    }

    if (portrait) {
      if (mode === 'show') {
        // During the show the winter wonderland fills the phone screen.
        drawCoverImage(c, rasterCastle, W, H);
      } else {
        // The invitation is full-bleed too: one continuous, realistic winter
        // painting from starry sky to snowy village, with no pasted-on edges.
        drawCoverImage(c, rasterCastle, W, H, true);
      }
    } else {
      // Wide screens become a cinematic poster: type on the left, the snowy
      // palace rising on the right from the same misty, darkened backdrop.
      var lift = mode === 'show' ? 1.96 : 1.83;
      var ah = H * lift;
      var aw = ah * 432 / 934;
      var ax = W * 0.705 - aw * 0.5;
      var ay = mode === 'show' ? -H * 0.225 : -H * 0.165;
      drawFeatheredArt(c, rasterCastle, ax, ay, aw, ah, aw * 0.105, Math.min(105, ah * 0.07));
    }
    // Gentle blue-hour veil adds contrast for the gold interface and fireworks.
    var veil = c.createLinearGradient(0, 0, 0, H);
    veil.addColorStop(0, 'rgba(3,8,24,0.10)');
    veil.addColorStop(0.48, 'rgba(4,8,24,0.015)');
    veil.addColorStop(1, 'rgba(6,5,18,0.10)');
    c.fillStyle = veil; c.fillRect(0, 0, W, H);
  }

  function buildRasterBackgrounds() {
    if (!rasterAssetsReady) return;
    paintRasterBackground(bgInviteCanvas, 'invite');
    paintRasterBackground(bgShowCanvas, 'show');
  }

  // ---------------------------------------------------------------------------
  // Engine state and particle constructors
  // ---------------------------------------------------------------------------
  var engine = {
    particles: [], rockets: [], texts: [], glows: [], reflections: [],
    time: 0, eventIndex: 0, ribbonLast: 0, arriving: false
  };
  var events = [];

  function registerLight(x, y, rgb, radius, strength, reflect) {
    var now = engine.time;
    engine.glows.push({ x: x, y: y, rgb: rgb, start: now, radius: radius, strength: strength });
    if (engine.glows.length > 34) engine.glows.shift();
    if (reflect !== false) {
      engine.reflections.push({
        x: x, rgb: rgb, start: now, radius: radius, strength: strength,
        duration: 2.5 + strength * 2.7, wobble: rr(0, TAU)
      });
      if (engine.reflections.length > 42) engine.reflections.shift();
    }
  }

  function baseParticle(x, y, vx, vy, rgb, o) {
    var radial = !!o.radial;
    var size = (o.size || 1) * (radial ? 1.09 : 1);
    var glow = (o.glow || 2.4) * (radial ? 1.04 : 1);
    var bright = [Math.round(rgb[0] + (255 - rgb[0]) * 0.25), Math.round(rgb[1] + (255 - rgb[1]) * 0.25), Math.round(rgb[2] + (255 - rgb[2]) * 0.25)];
    return {
      x: x, y: y, vx: vx, vy: vy, age: 0,
      life: o.life, drag: o.drag, gravity: o.gravity || 0,
      size: size, tail: o.tail || 0, glow: glow,
      rgb: rgb, css: rgbCss(rgb), cssBright: rgbCss(bright), sprite: glowSprite(rgb),
      tw: o.tw || 0, twPhase: rr(0, TAU), twSpeed: rr(8, 18),
      v0x: vx, v0y: vy, radial: radial,
      fadeIn: o.fadeIn || 0.035, soft: !!o.soft
    };
  }

  function sweepSpeed(radius, drag) {
    // Initial speed which travels approximately radius pixels under per-frame drag.
    return radius * (1 - drag) * 60 / Math.max(0.001, 1 - Math.pow(drag, 60));
  }

  function spawnPeony(x, y, o) {
    var colors = o.colors;
    var count = Math.max(10, Math.round(o.count * Q));
    var drag = o.drag == null ? 0.966 : o.drag;
    var speed = sweepSpeed(o.radius, drag);
    var smin = o.speedMin == null ? 0.82 : o.speedMin;
    var smax = o.speedMax == null ? 1.035 : o.speedMax;
    var twc = o.twinkleChance == null ? 0.11 : o.twinkleChance;
    for (var i = 0; i < count; i++) {
      var angle = (i / count) * TAU + rr(-0.026, 0.026);
      var v = speed * rr(smin, smax) * (o.flatten ? rr(0.88, 1.08) : 1);
      var rgb = colors[Math.floor(rr(0, 1) * colors.length) % colors.length];
      var life = o.life * rr(0.79, 1.14);
      engine.particles.push(baseParticle(x, y, Math.cos(angle) * v, Math.sin(angle) * v * (o.flatten || 1), rgb, {
        life: life, drag: drag, gravity: o.gravity == null ? 22 : o.gravity,
        size: rr(o.sizeMin || 0.82, o.sizeMax || 1.38), tail: o.tail == null ? 0.028 : o.tail,
        glow: rr((o.glow || 2.45) * 0.75, (o.glow || 2.45) * 1.12),
        tw: rr(0, 1) < twc ? rr(0.18, 0.44) : 0, fadeIn: 0.022, radial: true
      }));
    }
  }

  function spawnChrys(x, y, o) {
    var colors = o.colors;
    var count = Math.max(12, Math.round(o.count * Q));
    var drag = o.drag == null ? 0.9734 : o.drag;
    var speed = sweepSpeed(o.radius, drag);
    var twc = o.twinkleChance == null ? 0.19 : o.twinkleChance;
    for (var i = 0; i < count; i++) {
      var angle = (i / count) * TAU + rr(-0.032, 0.032);
      var v = speed * rr(0.76, 1.035);
      var rgb = colors[Math.floor(rr(0, 1) * colors.length) % colors.length];
      var life = o.life * rr(0.80, 1.15);
      engine.particles.push(baseParticle(x, y, Math.cos(angle) * v, Math.sin(angle) * v, rgb, {
        life: life, drag: drag, gravity: o.gravity == null ? 32 : o.gravity,
        size: rr(o.sizeMin || 1.0, o.sizeMax || 1.72), tail: o.tail == null ? 0.066 : o.tail,
        glow: rr((o.glow || 2.35) * 0.78, (o.glow || 2.35) * 1.12),
        tw: rr(0, 1) < twc ? rr(0.22, 0.5) : 0, fadeIn: 0.03, radial: true
      }));
    }
  }

  function spawnWillow(x, y, o) {
    var colors = o.colors;
    var count = Math.max(12, Math.round(o.count * Q));
    var drag = o.drag == null ? 0.972 : o.drag;
    var speed = sweepSpeed(o.radius, drag);
    for (var i = 0; i < count; i++) {
      var angle = (i / count) * TAU + rr(-0.03, 0.03);
      var v = speed * rr(0.81, 1.035);
      var rgb = colors[Math.floor(rr(0, 1) * colors.length) % colors.length];
      var life = o.life * rr(0.82, 1.17);
      engine.particles.push(baseParticle(x, y, Math.cos(angle) * v, Math.sin(angle) * v, rgb, {
        life: life, drag: drag, gravity: o.gravity == null ? 47 : o.gravity,
        size: rr(o.sizeMin || 1.0, o.sizeMax || 1.75), tail: o.tail == null ? 0.079 : o.tail,
        glow: rr((o.glow || 2.55) * 0.8, (o.glow || 2.55) * 1.12),
        tw: rr(0, 1) < 0.34 ? rr(0.25, 0.6) : 0, fadeIn: 0.035, radial: true
      }));
    }
  }

  function spawnRing(x, y, o) {
    var colors = o.colors;
    var count = Math.max(12, Math.round((o.count || 76) * Q));
    var drag = o.drag == null ? 0.961 : o.drag;
    var sweep = 1 - Math.pow(drag, 60);
    var factor = 60 * (1 - drag) / sweep;
    var tilt = o.tilt == null ? 0.42 : o.tilt;
    var rot = o.rotation || 0;
    var cr = Math.cos(rot), sr = Math.sin(rot);
    for (var i = 0; i < count; i++) {
      var a = i / count * TAU + rr(-0.018, 0.018);
      var ex = Math.cos(a) * o.radius * rr(0.975, 1.025);
      var ey = Math.sin(a) * o.radius * tilt * rr(0.975, 1.025);
      var vx = (ex * cr - ey * sr) * factor;
      var vy = (ex * sr + ey * cr) * factor;
      var rgb = colors[Math.floor(rr(0, 1) * colors.length) % colors.length];
      engine.particles.push(baseParticle(x, y, vx, vy, rgb, {
        life: o.life || 1.35 * rr(0.86, 1.12), drag: drag, gravity: o.gravity == null ? 9 : o.gravity,
        size: rr(0.9, 1.42), tail: o.tail == null ? 0.04 : o.tail,
        glow: rr(o.glow || 2.9, (o.glow || 2.9) * 1.15), tw: rr(0.16, 0.36), fadeIn: 0.045, radial: true
      }));
    }
  }

  // ---------- signature shapes that give each chapter its own silhouette ----------
  function spawnStar(x, y, size, colors, o) {
    o = o || {};
    var n = Math.round((o.count || 176) * Math.max(Q, 0.76));
    var drag = 0.964, speed = sweepSpeed(size, drag);
    var outer = size, inner = size * 0.455;
    for (var i = 0; i < n; i++) {
      // Walk evenly around the ten edges of a classic five-pointed star.
      var u = (i / n) * 10, edge = Math.floor(u) % 10, t = u - Math.floor(u);
      var a1 = -Math.PI / 2 + edge * Math.PI / 5, a2 = a1 + Math.PI / 5;
      var r1 = edge % 2 === 0 ? outer : inner, r2 = edge % 2 === 0 ? inner : outer;
      var tx = lerp(Math.cos(a1) * r1, Math.cos(a2) * r2, t);
      var ty = lerp(Math.sin(a1) * r1, Math.sin(a2) * r2, t);
      var fill = i % 5 === 0 ? rr(0.25, 0.62) : 1;
      var rgb = fill < 1 ? C.gold : colors[Math.floor(rr(0, 1) * colors.length) % colors.length];
      engine.particles.push(baseParticle(x, y, tx / size * speed * fill, ty / size * speed * fill, rgb, {
        life: (o.life || 1.84) * rr(0.84, 1.14), drag: drag, gravity: o.gravity == null ? 9 : o.gravity,
        size: rr(1.08, 1.84), tail: 0.020, glow: rr(2.9, 3.8), tw: rr(0.18, 0.50), fadeIn: 0.03, radial: true
      }));
    }
    registerLight(x, y, colors[0], size * 1.08, 0.88, false);
  }

  function spawnFlower(x, y, size, colors, coreColors, o) {
    o = o || {};
    var n = Math.round((o.count || 224) * Math.max(Q, 0.76));
    var drag = 0.965, speed = sweepSpeed(size, drag);
    var petals = o.petals || 5;
    for (var i = 0; i < n; i++) {
      var t = (i / n) * TAU + rr(-0.009, 0.009);
      var wave = Math.abs(Math.cos(petals * t * 0.5));
      var rrNorm = 0.22 + 0.78 * Math.pow(wave, 1.35);
      var fill = i % 5 === 0 ? rr(0.18, 0.58) : 1;
      var rgb = fill < 1 || rrNorm < 0.46 ? coreColors[Math.floor(rr(0, 1) * coreColors.length) % coreColors.length] : colors[Math.floor(rr(0, 1) * colors.length) % colors.length];
      engine.particles.push(baseParticle(x, y, Math.cos(t) * speed * rrNorm * fill, Math.sin(t) * speed * rrNorm * fill * 0.96, rgb, {
        life: (o.life || 1.95) * rr(0.84, 1.14), drag: drag, gravity: o.gravity == null ? 9 : o.gravity,
        size: rr(1.05, 1.82), tail: 0.020, glow: rr(2.9, 3.8), tw: rr(0.2, 0.52), fadeIn: 0.03, radial: true
      }));
    }
    registerLight(x, y, colors[0], size * 1.08, 0.88, false);
  }

  function spawnBear(x, y, size, colors, o) {
    o = o || {};
    var n = Math.round((o.count || 212) * Math.max(Q, 0.80));
    var drag = 0.964, speed = sweepSpeed(size, drag);
    for (var i = 0; i < n; i++) {
      var t = (i / n) * TAU + rr(-0.014, 0.014), cx = Math.cos(t), sy = Math.sin(t);
      // Radial silhouette of a round teddy head plus two round ears above it.
      var circles = [[0, 0.06, 1.00], [-0.72, -0.70, 0.43], [0.72, -0.70, 0.43]];
      var rrNorm = 0;
      for (var k = 0; k < circles.length; k++) {
        var ox = circles[k][0], oy = circles[k][1], cr = circles[k][2];
        var proj = cx * ox + sy * oy, disc = proj * proj - (ox * ox + oy * oy - cr * cr);
        if (disc >= 0) rrNorm = Math.max(rrNorm, proj + Math.sqrt(disc));
      }
      var fill = i % 4 === 0 ? rr(0.18, 0.68) : 1;
      var innerFace = fill < 1 && rr(0, 1) < 0.46;
      var rgb = innerFace ? coreColorsBear[Math.floor(rr(0, 1) * coreColorsBear.length) % coreColorsBear.length] : colors[Math.floor(rr(0, 1) * colors.length) % colors.length];
      engine.particles.push(baseParticle(x, y, cx * speed * rrNorm * fill, sy * speed * rrNorm * fill, rgb, {
        life: (o.life || 1.92) * rr(0.84, 1.14), drag: drag, gravity: o.gravity == null ? 8 : o.gravity,
        size: rr(1.06, 1.8), tail: 0.019, glow: rr(2.9, 3.75), tw: rr(0.16, 0.44), fadeIn: 0.03, radial: true
      }));
    }
    registerLight(x, y, colors[0], size * 1.12, 0.86, false);
  }
  var coreColorsBear = [C.champagne, C.ivory, C.peach, [255, 226, 178]];

  // A chubby milk-yellow baby dragon face made from tiny glowing embers.
  function spawnMilkDragon(x, y, R) {
    var step = R * 0.098, stepNorm = step / R;
    var warm = [[255, 222, 98], [255, 208, 81], [255, 231, 137], [255, 196, 87]];
    var horn = [[255, 132, 58], [255, 158, 73], [255, 111, 69]];
    var eye = [[62, 147, 255], [88, 191, 255], [57, 124, 255]];
    var cheek = [[255, 83, 135], [255, 112, 156], [255, 68, 119]];
    var cream = [C.ivory, C.champagne, C.white, C.peach];
    var items = [];
    function insideEllipse(px, py, ex, ey, rx, ry) {
      var dx = (px - ex) / rx, dy = (py - ey) / ry;
      return dx * dx + dy * dy <= 1;
    }
    function dot(px, py, colors, lift) {
      items.push({ x: x + px * R, y: y + py * R, rgb: colors[Math.floor(rr(0, 1) * colors.length) % colors.length], lift: lift || 0 });
    }
    // Round, warm-yellow head with holes left for the coloured facial features.
    for (var gy = -1.02; gy <= 1.12; gy += stepNorm) {
      for (var gx = -1.08; gx <= 1.08; gx += stepNorm) {
        if (gx * gx + (gy - 0.06) * (gy - 0.06) > 1.01) continue;
        if (insideEllipse(gx, gy, -0.53, -0.80, 0.30, 0.30) || insideEllipse(gx, gy, 0.53, -0.80, 0.30, 0.30)) continue;
        if (insideEllipse(gx, gy, -0.34, -0.09, 0.18, 0.18) || insideEllipse(gx, gy, 0.34, -0.09, 0.18, 0.18)) continue;
        if (insideEllipse(gx, gy, -0.67, 0.24, 0.18, 0.18) || insideEllipse(gx, gy, 0.67, 0.24, 0.18, 0.18)) continue;
        if (insideEllipse(gx, gy, 0, 0.39, 0.43, 0.255)) continue;
        var edge = (gx * gx + (gy - 0.06) * (gy - 0.06)) > 0.78;
        dot(gx, gy, edge ? warm : [warm[0], warm[1], warm[2]], rr(0, 1));
      }
    }
    function filledCircle(cx, cy, radius, colors, lift) {
      for (var py = -radius; py <= radius; py += stepNorm) {
        for (var px = -radius; px <= radius; px += stepNorm) {
          if (px * px + py * py <= radius * radius) dot(cx + px, cy + py, colors, lift);
        }
      }
    }
    // Two little golden-orange horns, bright blue eyes, rosy cheeks and cream muzzle.
    filledCircle(-0.53, -0.80, 0.255, horn, 0.6);
    filledCircle(0.53, -0.80, 0.255, horn, 0.6);
    filledCircle(-0.34, -0.09, 0.155, eye, 0.1);
    filledCircle(0.34, -0.09, 0.155, eye, 0.1);
    filledCircle(-0.68, 0.24, 0.145, cheek, 0.2);
    filledCircle(0.68, 0.24, 0.145, cheek, 0.2);
    for (var my = 0.17; my <= 0.63; my += stepNorm) {
      for (var mx = -0.43; mx <= 0.43; mx += stepNorm) {
        if (insideEllipse(mx, my, 0, 0.39, 0.43, 0.255)) dot(mx, my, cream, 0.25);
      }
    }
    // Nostrils and an upturned smile.
    filledCircle(-0.115, 0.335, 0.052, [255, 144, 107], 0.2);
    filledCircle(0.115, 0.335, 0.052, [255, 144, 107], 0.2);
    for (var mi = 0; mi <= 18; mi++) {
      var mt = -1 + mi / 9;
      dot(mt * 0.235, 0.455 - 0.070 * (1 - mt * mt), [[255, 91, 125], [255, 121, 143]], 0.25);
    }
    for (var di = 0; di < items.length; di++) {
      var d = items[di];
      engine.particles.push(baseParticle(d.x, d.y, rr(-0.012, 0.012) * U, rr(-0.015, 0.004) * U, d.rgb, {
        life: rr(1.62, 2.12), drag: 0.989, gravity: rr(-1.4, 1.0), size: rr(1.2, 1.9), tail: 0,
        glow: rr(3.05, 4.65) * (0.92 + d.lift * 0.12), tw: rr(0.10, 0.34), fadeIn: 0.10
      }));
    }
    registerLight(x, y, [255, 214, 112], R * 1.1, 0.68, false);
  }

  function spawnVortex(x, y, size, colors, o) {
    o = o || {};
    var arms = o.arms || 3;
    var perArm = Math.round((o.count || 220) / arms * Math.max(Q, 0.72));
    for (var arm = 0; arm < arms; arm++) {
      for (var i = 0; i < perArm; i++) {
        var t = (i + rr(0.1, 0.9)) / perArm;
        var angle = arm * TAU / arms + t * TAU * 1.72 + (o.rotation || 0);
        var radius = size * (0.055 + Math.pow(t, 0.88) * 0.945);
        var rgb = colors[Math.floor(rr(0, 1) * colors.length) % colors.length];
        var px = x + Math.cos(angle) * radius;
        var py = y + Math.sin(angle) * radius * 0.72;
        var swirl = rr(0.006, 0.024) * U * (0.35 + t);
        engine.particles.push(baseParticle(px, py, -Math.sin(angle) * swirl, Math.cos(angle) * swirl * 0.72 - rr(0.002, 0.010) * U, rgb, {
          life: rr(1.05, 1.95), drag: 0.994, gravity: rr(-1.5, 3.5), size: rr(1.0, 1.8), tail: rr(0.025, 0.065),
          glow: rr(2.4, 3.7), tw: rr(0.2, 0.6), fadeIn: 0.10
        }));
      }
    }
    // A glowing galactic core anchors the spiral.
    engine.particles.push(baseParticle(x, y, 0, 0, [255, 245, 220], {
      life: 1.45, drag: 1, gravity: 0, size: 1, tail: 0, glow: U * rr(0.023, 0.030), tw: 0.1, fadeIn: 0.08
    }));
    registerLight(x, y, colors[0], size, 0.72, false);
  }

  function spawnTripleRings(x, y, size, palettes, o) {
    o = o || {};
    // Three jewel-like rings linked in a loose triangle, each tilted differently.
    spawnRing(x - size * 0.42, y + size * 0.10, { radius: size * 0.72, colors: palettes[0], count: 210, tilt: 0.72, rotation: -0.24, drag: 0.960, gravity: 7, tail: 0.040, glow: 3.25, life: 1.56 });
    spawnRing(x + size * 0.42, y + size * 0.10, { radius: size * 0.72, colors: palettes[1], count: 210, tilt: 0.52, rotation: 0.30, drag: 0.960, gravity: 8, tail: 0.038, glow: 3.25, life: 1.56 });
    spawnRing(x, y - size * 0.34, { radius: size * 0.72, colors: palettes[2], count: 210, tilt: 0.88, rotation: 0.02, drag: 0.962, gravity: 6, tail: 0.036, glow: 3.25, life: 1.50 });
    registerLight(x, y, palettes[0][0], size, 0.8, false);
  }

  // Every main shell now has a visible lift phase: a sparkling comet leaves the
  // lake shore below, climbs toward the selected point, and only blooms on arrival.
  function liftFromBottom(kind, x, y, radius, colors, o) {
    if (engine.arriving || o.rocketArrival) return false;
    var height = clamp((horizon - y) / Math.max(1, horizon), 0.12, 0.92);
    var flight = o.flightTime || (0.46 + height * 0.28);
    var side = rnd() < 0.5 ? -1 : 1;
    var startX = clamp(x + side * W * rr(0.035, 0.085), W * 0.035, W * 0.965);
    var startY = horizon + lakeH * rr(0.025, 0.085);
    var curve = (rnd() - 0.5) * U * 0.095;
    var arrivingOptions = Object.assign({}, o, { rocketArrival: true });
    var launchRgb = o.launchRgb || [255, 222, 164];
    launchRocket(engine.time, startX, startY, x, y, flight, launchRgb, curve, function () {
      if (kind === 'chrys') fireChrys(x, y, radius, colors, arrivingOptions);
      else if (kind === 'willow') fireWillow(x, y, radius, colors, arrivingOptions);
      else if (kind === 'ring') fireRing(x, y, radius, colors, arrivingOptions);
      else firePeony(x, y, radius, colors, arrivingOptions);
    });
    return true;
  }

  function firePeony(x, y, radius, colors, o) {
    o = o || {};
    if (liftFromBottom('peony', x, y, radius, colors, o)) return;
    if (engine.arriving || o.rocketArrival) {
      radius *= portrait ? 1.42 : 1.11;
      o = Object.assign({}, o, { count: Math.round((o.count || 170) * (portrait ? 1.48 : 1.24)), life: (o.life || 1.75) * 1.10 });
    }
    var opt = Object.assign({}, o, { radius: radius, colors: colors });
    opt.count = opt.count || 170;
    spawnPeony(x, y, opt);
    var strength = clamp(radius / (0.29 * U), 0.28, 1);
    registerLight(x, y, o.reflectColor || colors[0], radius, strength, o.reflect !== false);
  }
  function fireChrys(x, y, radius, colors, o) {
    o = o || {};
    if (liftFromBottom('chrys', x, y, radius, colors, o)) return;
    if (engine.arriving || o.rocketArrival) {
      radius *= portrait ? 1.42 : 1.11;
      o = Object.assign({}, o, { count: Math.round((o.count || 210) * (portrait ? 1.48 : 1.24)), life: (o.life || 2.25) * 1.10 });
    }
    var opt = Object.assign({}, o, { radius: radius, colors: colors });
    opt.count = opt.count || 210;
    spawnChrys(x, y, opt);
    registerLight(x, y, o.reflectColor || colors[0], radius, clamp(radius / (0.29 * U), 0.28, 1), o.reflect !== false);
  }
  function fireWillow(x, y, radius, colors, o) {
    o = o || {};
    if (liftFromBottom('willow', x, y, radius, colors, o)) return;
    if (engine.arriving || o.rocketArrival) {
      radius *= portrait ? 1.38 : 1.09;
      o = Object.assign({}, o, { count: Math.round((o.count || 190) * (portrait ? 1.44 : 1.22)), life: (o.life || 2.8) * 1.10 });
    }
    var opt = Object.assign({}, o, { radius: radius, colors: colors });
    opt.count = opt.count || 190;
    spawnWillow(x, y, opt);
    registerLight(x, y, o.reflectColor || colors[0], radius, clamp(radius / (0.29 * U), 0.3, 1), o.reflect !== false);
  }
  function fireRing(x, y, radius, colors, o) {
    o = o || {};
    if (liftFromBottom('ring', x, y, radius, colors, o)) return;
    if (engine.arriving || o.rocketArrival) {
      radius *= portrait ? 1.30 : 1.08;
      o = Object.assign({}, o, { count: Math.round((o.count || 76) * (portrait ? 1.36 : 1.18)) });
    }
    var opt = Object.assign({}, o, { radius: radius, colors: colors });
    spawnRing(x, y, opt);
    registerLight(x, y, o.reflectColor || colors[0], radius, clamp(radius / (0.23 * U), 0.2, 0.72), o.reflect !== false);
  }

  function launchRocket(at, startX, startY, targetX, targetY, duration, rgb, curve, onDone) {
    engine.rockets.push({
      at: at, x: startX, y: startY, sx: startX, sy: startY, tx: targetX, ty: targetY,
      age: Math.max(0, engine.time - at), duration: duration, rgb: rgb,
      css: rgbCss(rgb), sprite: glowSprite(rgb), curve: curve, onDone: onDone, carry: 0
    });
  }

  // ---------------------------------------------------------------------------
  // Text made of golden sparks
  // ---------------------------------------------------------------------------
  function sampleText(text, o) {
    var fs = o.fontSize;
    var ch = Math.ceil(fs * 1.52);
    var off = document.createElement('canvas');
    off.width = Math.ceil(W);
    off.height = ch;
    var c = off.getContext('2d', { willReadFrequently: true });
    c.clearRect(0, 0, off.width, off.height);
    c.textAlign = 'center';
    c.textBaseline = 'middle';
    c.font = (o.weight || 900) + ' ' + fs + 'px ' + o.font;
    if ('letterSpacing' in c) c.letterSpacing = o.letterSpacing || '0px';
    c.fillStyle = '#fff';
    c.fillText(text, W / 2, ch / 2 + fs * (o.shiftY || 0));
    var data = c.getImageData(0, 0, off.width, off.height).data;
    var step = o.step || (W < 600 ? 2.25 : Math.max(2.55, fs / 92));
    var pts = [];
    var tr = mulberry32(o.seed || 7107);
    var cyTop = o.cy - ch / 2;
    var rowCount = Math.floor(ch / step), colCount = Math.floor(off.width / step);
    for (var row = 0; row < rowCount; row++) {
      var yy = Math.floor((row + 0.5) * step);
      for (var col = 0; col < colCount; col++) {
        var xx = Math.floor((col + 0.5) * step);
        if (data[(yy * off.width + xx) * 4 + 3] > 72) {
          pts.push({ x: xx + (tr() - 0.5) * step * 0.75, y: cyTop + yy + (tr() - 0.5) * step * 0.75, r: tr() });
        }
      }
    }
    // Safety cap; thinning is evenly spread, so the glyph stays legible.
    var cap = o.maxCount || 2600;
    if (pts.length > cap) {
      var kept = [];
      for (var k = 0; k < cap; k++) kept.push(pts[Math.floor((k + tr() * 0.72) * pts.length / cap)]);
      pts = kept;
    }
    var particles = [];
    var colors = o.colors || [C.gold, C.champagne, C.gold, [255, 217, 125]];
    for (var i = 0; i < pts.length; i++) {
      var p = pts[i];
      var rgb = colors[Math.floor(tr() * colors.length) % colors.length];
      var dx = p.x - W / 2, dy = p.y - o.cy;
      var dist = Math.sqrt(dx * dx + dy * dy) + 1;
      var a = tr() * TAU;
      var sx, sy, rvx, rvy;
      if (o.mode === 'burst') {
        var startR = rr(0.015, 0.085) * U;
        sx = W / 2 + Math.cos(a) * startR;
        sy = o.cy + Math.sin(a) * startR * 0.7;
        rvx = dx / dist * U * rr(0.10, 0.24) + Math.cos(a) * U * rr(0.015, 0.07);
        rvy = dy / dist * U * rr(0.10, 0.24) + Math.sin(a) * U * rr(0.015, 0.07) - U * 0.018;
      } else {
        var spread = o.spread || 0.33;
        sx = p.x + (tr() - 0.5) * U * spread + dx / dist * U * rr(0, 0.08);
        sy = p.y + (tr() - 0.52) * U * spread * 0.76 + dy / dist * U * rr(0, 0.07);
        rvx = dx / dist * U * rr(0.055, 0.22) + (tr() - 0.5) * U * 0.09;
        rvy = dy / dist * U * rr(0.045, 0.19) - U * rr(0.015, 0.08) + (tr() - 0.5) * U * 0.07;
      }
      particles.push({
        tx: p.x, ty: p.y, sx: sx, sy: sy, rvx: rvx, rvy: rvy,
        phase: tr() * TAU, speed: rr(10, 22), orbit: (tr() - 0.5) * U * 0.032,
        size: rr(o.sizeMin || 2.15, o.sizeMax || 3.0), rgb: rgb, sprite: glowSprite(rgb),
        delay: tr() * (o.delayMax || 0.04), white: tr() < 0.13
      });
    }
    engine.texts.push({
      start: o.start, inDur: o.inDur, hold: o.hold, outDur: o.outDur,
      total: o.inDur + o.hold + o.outDur, cx: W / 2, cy: o.cy,
      particles: particles, mode: o.mode || 'drift', tag: text
    });
  }

  // ---------------------------------------------------------------------------
  // The 39.4-second show, aligned to the original 23:59:55 idea:
  // 3 · 2 · 1 assemble in the first five seconds; "2027 新年快乐" lands at midnight.
  // ---------------------------------------------------------------------------
  function buildTimeline() {
    events = [];
    function at(t, fn) { events.push({ t: t, fn: fn }); }
    function px(fx) { return fx * W; }
    function hy(fy) { return fy * horizon; }
    function direct(t, fn) {
      // Reserve a clear window for the baby-dragon ember portrait.
      if (t > 8.3 && t < 9.9) return;
      at(t, fn);
    }
    function rocketEvent(launchT, fromX, toX, toY, dur, kind, radius, colors, opt, rocketRgb) {
      at(launchT, function () {
        var sx = px(fromX), sy = horizon - 1, tx = px(toX), ty = hy(toY);
        var curve = (rnd() - 0.5) * U * 0.07;
        launchRocket(launchT, sx, sy, tx, ty, dur, rocketRgb || colors[0], curve, function (ex, ey) {
          if (kind === 'chrys') fireChrys(ex, ey, radius, colors, opt);
          else if (kind === 'willow') fireWillow(ex, ey, radius, colors, opt);
          else if (kind === 'ring') fireRing(ex, ey, radius, colors, opt);
          else firePeony(ex, ey, radius, colors, opt);
        });
      });
    }
    function shapeRocket(launchT, fromX, toX, toY, dur, rgb, fn) {
      at(launchT, function () {
        var sx = px(fromX), sy = horizon + lakeH * 0.045, tx = px(toX), ty = hy(toY);
        var curve = (rnd() - 0.5) * U * 0.11;
        launchRocket(launchT, sx, sy, tx, ty, dur, rgb, curve, fn);
      });
    }

    // ----- 00:00 — opening breath, before the digits -----
    direct(0.01, function () {
      firePeony(px(0.185), hy(0.365), U * 0.108, [C.rose, C.pink, C.hot], { count: 112, life: 1.42, gravity: 24, drag: 0.963, tail: 0.04, glow: 2.8 });
    });
    direct(0.10, function () {
      firePeony(px(0.825), hy(0.325), U * 0.118, [C.violet, C.lavender, C.royal], { count: 118, life: 1.52, gravity: 20, drag: 0.964, tail: 0.04, glow: 2.8 });
    });
    direct(0.21, function () {
      fireChrys(px(0.50), hy(0.255), U * 0.218, [C.champagne, C.gold, C.ivory, C.peach], { count: 230, life: 1.52, gravity: 31, drag: 0.973, tail: 0.072, glow: 2.55 });
      spawnPeony(px(0.50), hy(0.255), { radius: U * 0.085, colors: [C.ivory, C.white, C.gold], count: 82, life: 1.18, gravity: 16, drag: 0.968, tail: 0.03, glow: 2.9 });
    });

    // Tiny golden ascents frame the countdown without crowding the digits.
    rocketEvent(0.88, 0.105, 0.135, 0.445, 0.92, 'peony', U * 0.065, [C.gold, C.champagne, C.ivory], { count: 62, life: 1.22, gravity: 22, drag: 0.964, tail: 0.03, glow: 2.9 });
    rocketEvent(1.57, 0.865, 0.885, 0.36, 0.94, 'peony', U * 0.058, [C.champagne, C.gold, C.peach], { count: 56, life: 1.2, gravity: 20, drag: 0.964, tail: 0.03, glow: 2.9 });
    rocketEvent(2.31, 0.095, 0.105, 0.405, 0.98, 'peony', U * 0.068, [C.gold, C.rose, C.champagne], { count: 66, life: 1.28, gravity: 22, drag: 0.964, tail: 0.032, glow: 2.9 });
    rocketEvent(2.97, 0.88, 0.865, 0.397, 0.94, 'peony', U * 0.062, [C.champagne, C.gold, C.ivory], { count: 60, life: 1.24, gravity: 21, drag: 0.964, tail: 0.03, glow: 2.9 });
    rocketEvent(3.66, 0.23, 0.275, 0.36, 0.90, 'peony', U * 0.075, [C.gold, C.peach, C.champagne], { count: 78, life: 1.36, gravity: 22, drag: 0.964, tail: 0.034, glow: 2.9 });
    rocketEvent(3.80, 0.77, 0.725, 0.37, 0.92, 'peony', U * 0.067, [C.lilac, C.gold, C.champagne], { count: 70, life: 1.3, gravity: 20, drag: 0.964, tail: 0.032, glow: 2.9 });

    // The three count-down digits are painted with brass-gold sparks.
    [['3', 1.08, 31], ['2', 2.08, 32], ['1', 3.08, 33]].forEach(function (item) {
      at(item[1], function () {
        var digitSize = Math.min(W * (portrait ? 0.54 : 0.205), horizon * 0.43);
        sampleText(item[0], {
          start: item[1], inDur: 0.47, hold: 0.57, outDur: 0.43,
          fontSize: digitSize, weight: 900, font: '"Avenir Next","Arial Black","Helvetica Neue",Arial,sans-serif',
          cy: horizon * 0.38, colors: [C.gold, C.champagne, C.gold, [255, 222, 137]], mode: 'drift',
          seed: item[2], spread: 0.30, step: W < 600 ? 2.08 : Math.max(2.35, digitSize / 92), maxCount: 2500,
          sizeMin: 2.25, sizeMax: 3.25, delayMax: 0.035
        });
      });
    });

    // ----- Midnight: the title ignites with the first full-orchestra chord -----
    at(4.54, function () {
      var size = Math.min(W * (portrait ? 0.238 : 0.143), horizon * 0.36);
      sampleText('2027', {
        start: 4.54, inDur: 0.47, hold: 2.02, outDur: 0.68,
        fontSize: size, weight: 900, font: '"Avenir Next","Arial Black","Helvetica Neue",Arial,sans-serif',
        cy: horizon * 0.292, colors: [C.gold, C.champagne, C.gold, [255, 219, 129]], mode: 'burst',
        seed: 20270, step: W < 600 ? 2.05 : Math.max(2.35, size / 90), maxCount: 3100, sizeMin: 2.25, sizeMax: 3.2, delayMax: 0.045
      });
    });
    at(4.89, function () {
      var size = Math.min(W * (portrait ? 0.112 : 0.052), horizon * 0.095);
      sampleText('新年快乐', {
        start: 4.89, inDur: 0.50, hold: 1.58, outDur: 0.66,
        fontSize: size, weight: 700, font: '"Kaiti SC","STKaiti","KaiTi","Songti SC","STSong","Noto Serif CJK SC",serif',
        cy: horizon * 0.419, colors: [C.ivory, C.champagne, C.ivory, [255, 225, 166]], mode: 'drift',
        seed: 20271, spread: 0.26, step: W < 600 ? 1.92 : Math.max(2.15, size / 53), maxCount: 2350,
        sizeMin: 2.05, sizeMax: 2.9, delayMax: 0.035
      });
    });

    direct(4.80, function () {
      firePeony(px(0.165), hy(0.37), U * 0.205, [C.rose, C.hot, C.pink], { count: 215, life: 2.0, gravity: 22, drag: 0.966, tail: 0.04, glow: 3.0 });
      firePeony(px(0.835), hy(0.355), U * 0.208, [C.violet, C.lavender, C.royal], { count: 215, life: 2.04, gravity: 19, drag: 0.966, tail: 0.038, glow: 3.0 });
      spawnPeony(px(0.115), hy(0.585), U * 0.118, { colors: [C.pink, C.champagne, C.peach, C.lavender], count: 132, life: 2.9, gravity: -2.3, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.021, glow: 3.05, sizeMin: 1.05, sizeMax: 1.55, twinkleChance: 0.34 });
    });
    direct(4.84, function () {
      spawnPeony(px(0.31), hy(0.617), U * 0.125, { colors: [C.rose, C.peach, C.gold, C.violet], count: 136, life: 3.0, gravity: -2.0, drag: 0.951, speedMin: 0.5, speedMax: 1.0, tail: 0.021, glow: 3.05, sizeMin: 1.05, sizeMax: 1.58, twinkleChance: 0.34 });
      spawnPeony(px(0.53), hy(0.615), U * 0.132, { colors: [C.aqua, C.sky, C.pink, C.champagne], count: 142, life: 3.05, gravity: -2.2, drag: 0.951, speedMin: 0.5, speedMax: 1.0, tail: 0.021, glow: 3.05, sizeMin: 1.05, sizeMax: 1.55, twinkleChance: 0.34 });
    });
    direct(4.90, function () {
      spawnPeony(px(0.73), hy(0.605), U * 0.128, { colors: [C.lilac, C.violet, C.champagne, C.mint], count: 138, life: 3.02, gravity: -2.1, drag: 0.951, speedMin: 0.5, speedMax: 1.0, tail: 0.021, glow: 3.05, sizeMin: 1.05, sizeMax: 1.56, twinkleChance: 0.34 });
      spawnPeony(px(0.90), hy(0.575), U * 0.112, { colors: [C.gold, C.peach, C.rose, C.aqua], count: 124, life: 2.9, gravity: -2.0, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.021, glow: 3.05, sizeMin: 1.02, sizeMax: 1.52, twinkleChance: 0.34 });
    });

    direct(5.31, function () {
      firePeony(px(0.49), hy(0.54), U * 0.135, [C.champagne, C.peach, C.gold, C.ivory], { count: 142, life: 1.68, gravity: 21, drag: 0.965, tail: 0.03, glow: 2.8, reflectColor: C.champagne });
      spawnPeony(px(0.50), hy(0.54), { radius: U * 0.048, colors: [C.white, C.aqua, C.rose], count: 62, life: 1.15, gravity: 14, drag: 0.96, tail: 0.018, glow: 3.0 });
    });
    direct(5.77, function () {
      fireRing(px(0.864), hy(0.437), U * 0.071, [C.cyan, C.aqua, C.sky, C.white], { count: 82, tilt: 0.9, rotation: -0.26, life: 1.46, drag: 0.956, gravity: 12, tail: 0.036, glow: 3.05 });
    });
    direct(6.20, function () {
      fireChrys(px(0.238), hy(0.248), U * 0.183, [C.hot, C.rose, C.pink, C.gold], { count: 196, life: 2.14, gravity: 31, drag: 0.9725, tail: 0.064, glow: 2.7 });
      spawnPeony(px(0.238), hy(0.248), { radius: U * 0.076, colors: [C.champagne, C.ivory, C.rose], count: 86, life: 1.44, gravity: 19, drag: 0.965, tail: 0.03, glow: 3.0 });
    });
    direct(6.27, function () {
      fireChrys(px(0.762), hy(0.236), U * 0.224, [C.violet, C.lavender, C.royal, C.blue], { count: 232, life: 2.38, gravity: 32, drag: 0.973, tail: 0.067, glow: 2.65 });
      spawnPeony(px(0.762), hy(0.236), { radius: U * 0.083, colors: [C.ivory, C.sky, C.lavender], count: 96, life: 1.5, gravity: 18, drag: 0.965, tail: 0.03, glow: 3.0 });
    });
    direct(6.69, function () {
      spawnPeony(px(0.58), hy(0.588), U * 0.13, { colors: [C.mint, C.aqua, C.champagne, C.rose, C.lilac], count: 138, life: 2.95, gravity: -2.4, drag: 0.951, speedMin: 0.5, speedMax: 1.0, tail: 0.021, glow: 3.05, sizeMin: 1.05, sizeMax: 1.55, twinkleChance: 0.35 });
    });
    direct(7.02, function () {
      fireWillow(px(0.675), hy(0.19), U * 0.215, [C.gold, C.champagne, C.peach, C.ivory], { count: 225, life: 2.55, gravity: 45, drag: 0.972, tail: 0.079, glow: 2.55 });
    });
    direct(7.34, function () {
      firePeony(px(0.145), hy(0.30), U * 0.15, [C.rose, C.red, C.pink, C.gold], { count: 148, life: 1.75, gravity: 23, drag: 0.965, tail: 0.035, glow: 2.85 });
      firePeony(px(0.565), hy(0.318), U * 0.158, [C.lavender, C.violet, C.blue, C.lilac], { count: 158, life: 1.82, gravity: 21, drag: 0.966, tail: 0.036, glow: 2.85 });
    });
    direct(7.72, function () {
      spawnPeony(px(0.34), hy(0.59), U * 0.112, { colors: [C.rose, C.aqua, C.peach, C.gold, C.violet], count: 122, life: 2.75, gravity: -2.2, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, sizeMin: 1.02, sizeMax: 1.5, twinkleChance: 0.35 });
      spawnPeony(px(0.81), hy(0.565), U * 0.105, { colors: [C.champagne, C.mint, C.lavender, C.pink], count: 112, life: 2.68, gravity: -2.1, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, sizeMin: 1.02, sizeMax: 1.5, twinkleChance: 0.35 });
    });
    direct(8.03, function () {
      firePeony(px(0.885), hy(0.35), U * 0.148, [C.hot, C.rose, C.pink, C.champagne], { count: 144, life: 1.78, gravity: 22, drag: 0.965, tail: 0.035, glow: 2.85 });
      fireRing(px(0.08), hy(0.432), U * 0.061, [C.sky, C.cyan, C.aqua, C.white], { count: 72, tilt: 0.82, rotation: 0.42, life: 1.38, drag: 0.955, gravity: 10, tail: 0.034, glow: 3.0 });
    });
    direct(8.41, function () {
      fireChrys(px(0.315), hy(0.232), U * 0.178, [C.violet, C.royal, C.lavender, C.pink], { count: 190, life: 2.12, gravity: 29, drag: 0.972, tail: 0.062, glow: 2.65 });
      firePeony(px(0.742), hy(0.287), U * 0.168, [C.gold, C.champagne, C.peach, C.rose], { count: 166, life: 1.88, gravity: 22, drag: 0.965, tail: 0.04, glow: 2.9, reflectColor: C.gold });
    });
    direct(8.78, function () {
      spawnPeony(px(0.16), hy(0.595), U * 0.112, { colors: [C.pink, C.gold, C.aqua, C.lilac], count: 116, life: 2.75, gravity: -2, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
      spawnPeony(px(0.44), hy(0.622), U * 0.12, { colors: [C.rose, C.champagne, C.violet, C.mint], count: 124, life: 2.8, gravity: -2, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
      spawnPeony(px(0.70), hy(0.603), U * 0.108, { colors: [C.peach, C.aqua, C.lavender, C.gold], count: 110, life: 2.7, gravity: -2, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
      spawnPeony(px(0.91), hy(0.58), U * 0.092, { colors: [C.violet, C.pink, C.champagne], count: 92, life: 2.6, gravity: -2, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
    });
    direct(9.15, function () {
      fireChrys(px(0.125), hy(0.415), U * 0.156, [C.cyan, C.blue, C.sky, C.aqua], { count: 172, life: 1.95, gravity: 25, drag: 0.97, tail: 0.056, glow: 2.75, reflectColor: C.cyan });
      firePeony(px(0.36), hy(0.305), U * 0.143, [C.rose, C.pink, C.peach, C.champagne], { count: 140, life: 1.7, gravity: 22, drag: 0.965, tail: 0.034, glow: 2.85 });
    });
    direct(9.54, function () {
      firePeony(px(0.16), hy(0.28), U * 0.164, [C.pink, C.rose, C.hot, C.champagne], { count: 164, life: 1.88, gravity: 22, drag: 0.965, tail: 0.04, glow: 2.9 });
    });
    direct(9.58, function () {
      fireChrys(px(0.495), hy(0.22), U * 0.252, [C.ivory, C.champagne, C.gold, C.peach], { count: 302, life: 2.44, gravity: 34, drag: 0.973, tail: 0.067, glow: 2.7 });
      spawnPeony(px(0.495), hy(0.22), { radius: U * 0.095, colors: [C.white, C.ivory, C.gold, C.rose], count: 112, life: 1.56, gravity: 18, drag: 0.965, tail: 0.03, glow: 3.1 });
    });
    direct(9.70, function () {
      fireChrys(px(0.82), hy(0.24), U * 0.181, [C.violet, C.lavender, C.royal, C.gold], { count: 188, life: 2.18, gravity: 29, drag: 0.972, tail: 0.062, glow: 2.7 });
    });
    direct(10.02, function () {
      fireRing(px(0.89), hy(0.45), U * 0.073, [C.blue, C.sky, C.cyan, C.white], { count: 82, tilt: 0.94, rotation: -0.2, life: 1.4, drag: 0.956, gravity: 11, tail: 0.035, glow: 3.05 });
      firePeony(px(0.09), hy(0.29), U * 0.132, [C.lavender, C.violet, C.lilac, C.rose], { count: 136, life: 1.74, gravity: 23, drag: 0.965, tail: 0.035, glow: 2.85 });
    });
    direct(10.30, function () {
      firePeony(px(0.30), hy(0.345), U * 0.148, [C.red, C.rose, C.peach, C.champagne], { count: 144, life: 1.78, gravity: 23, drag: 0.965, tail: 0.036, glow: 2.9 });
      firePeony(px(0.092), hy(0.495), U * 0.099, [C.aqua, C.cyan, C.blue], { count: 108, life: 1.58, gravity: 19, drag: 0.965, tail: 0.035, glow: 2.9 });
    });
    direct(10.58, function () {
      fireChrys(px(0.675), hy(0.225), U * 0.18, [C.royal, C.violet, C.blue, C.lavender], { count: 190, life: 2.16, gravity: 30, drag: 0.972, tail: 0.062, glow: 2.7 });
    });
    direct(10.80, function () {
      firePeony(px(0.615), hy(0.292), U * 0.174, [C.hot, C.rose, C.pink, C.gold], { count: 178, life: 1.9, gravity: 22, drag: 0.965, tail: 0.041, glow: 2.9 });
      firePeony(px(0.185), hy(0.365), U * 0.13, [C.lavender, C.rose, C.ivory, C.lilac], { count: 128, life: 1.68, gravity: 21, drag: 0.965, tail: 0.035, glow: 2.85 });
    });
    direct(11.06, function () {
      firePeony(px(0.228), hy(0.30), U * 0.19, [C.rose, C.pink, C.gold, C.lavender], { count: 196, life: 2.0, gravity: 23, drag: 0.966, tail: 0.043, glow: 2.95 });
      fireChrys(px(0.712), hy(0.25), U * 0.21, [C.champagne, C.gold, C.peach, C.ivory], { count: 218, life: 2.2, gravity: 31, drag: 0.9725, tail: 0.068, glow: 2.65 });
      firePeony(px(0.905), hy(0.48), U * 0.101, [C.aqua, C.cyan, C.mint, C.sky], { count: 112, life: 1.6, gravity: 18, drag: 0.965, tail: 0.035, glow: 2.9 });
      spawnPeony(px(0.15), hy(0.608), U * 0.105, { colors: [C.pink, C.gold, C.lavender, C.peach], count: 106, life: 2.65, gravity: -2.2, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.35 });
      spawnPeony(px(0.85), hy(0.60), U * 0.1, { colors: [C.cyan, C.rose, C.champagne, C.violet], count: 102, life: 2.62, gravity: -2.2, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.35 });
    });
    direct(11.31, function () {
      firePeony(px(0.475), hy(0.255), U * 0.163, [C.champagne, C.peach, C.rose, C.ivory], { count: 158, life: 1.82, gravity: 22, drag: 0.965, tail: 0.039, glow: 2.9 });
      spawnPeony(px(0.39), hy(0.613), U * 0.116, { colors: [C.aqua, C.gold, C.pink, C.violet], count: 118, life: 2.74, gravity: -2.1, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
      spawnPeony(px(0.63), hy(0.607), U * 0.11, { colors: [C.rose, C.champagne, C.mint, C.lavender], count: 112, life: 2.7, gravity: -2.1, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
    });

    // ----- 11.7–23s: a continuous carousel of paired blossoms replaces the old sparse interlude -----
    // Each pair overlaps the previous one, so the sky never falls empty while the music flows.
    var bridgeShells = [
      [12.04, 0.185, 0.315, 0.146, [C.rose, C.pink, C.peach],   0.795, 0.29, 0.152, [C.violet, C.blue, C.lavender]],
      [12.61, 0.365, 0.235, 0.166, [C.gold, C.champagne, C.peach], 0.68, 0.35, 0.148, [C.cyan, C.sky, C.aqua]],
      [13.17, 0.155, 0.29, 0.142, [C.hot, C.rose, C.gold],       0.815, 0.31, 0.154, [C.lavender, C.violet, C.lilac]],
      [13.72, 0.485, 0.215, 0.175, [C.gold, C.ivory, C.champagne], 0.76, 0.34, 0.15, [C.rose, C.pink, C.champagne]],
      [14.28, 0.215, 0.34, 0.15, [C.blue, C.sky, C.aqua],         0.61, 0.27, 0.16, [C.rose, C.hot, C.gold]],
      [14.84, 0.39, 0.25, 0.162, [C.violet, C.lavender, C.pink],   0.78, 0.27, 0.155, [C.gold, C.peach, C.ivory]],
      [15.40, 0.235, 0.27, 0.154, [C.pink, C.rose, C.peach],       0.55, 0.24, 0.18, [C.champagne, C.gold, C.ivory]],
      [15.96, 0.12, 0.35, 0.142, [C.aqua, C.cyan, C.sky],         0.80, 0.305, 0.153, [C.hot, C.rose, C.gold]],
      [16.52, 0.30, 0.225, 0.158, [C.gold, C.peach, C.champagne], 0.70, 0.345, 0.148, [C.violet, C.lavender, C.blue]],
      [17.08, 0.178, 0.295, 0.147, [C.rose, C.pink, C.lavender],  0.83, 0.30, 0.145, [C.aqua, C.mint, C.gold]],
      [17.64, 0.35, 0.24, 0.164, [C.violet, C.royal, C.lavender],  0.75, 0.335, 0.15, [C.pink, C.rose, C.champagne]],
      [18.20, 0.455, 0.215, 0.18, [C.champagne, C.gold, C.ivory, C.peach], 0.77, 0.30, 0.152, [C.rose, C.hot, C.gold]],
      [18.76, 0.15, 0.325, 0.145, [C.mint, C.aqua, C.sky],        0.79, 0.27, 0.156, [C.lavender, C.violet, C.lilac]],
      [19.32, 0.24, 0.26, 0.158, [C.pink, C.rose, C.champagne],   0.71, 0.32, 0.15, [C.gold, C.peach, C.ivory]],
      [19.90, 0.36, 0.225, 0.163, [C.lavender, C.violet, C.pink],  0.82, 0.305, 0.15, [C.rose, C.hot, C.gold]],
      [20.46, 0.225, 0.27, 0.167, [C.gold, C.champagne, C.peach], 0.64, 0.24, 0.172, [C.pink, C.rose, C.ivory]],
      [21.02, 0.14, 0.31, 0.142, [C.aqua, C.cyan, C.lavender],     0.81, 0.30, 0.151, [C.violet, C.pink, C.champagne]],
      [21.58, 0.47, 0.22, 0.165, [C.rose, C.gold, C.peach],        0.73, 0.25, 0.16, [C.champagne, C.gold, C.ivory]],
      [22.12, 0.275, 0.29, 0.15, [C.violet, C.lavender, C.blue],   0.81, 0.315, 0.148, [C.gold, C.peach, C.rose]],
      [22.62, 0.385, 0.235, 0.162, [C.pink, C.rose, C.lilac],       0.62, 0.275, 0.16, [C.aqua, C.sky, C.mint]]
    ];
    bridgeShells.forEach(function (b, idx) {
      // Leave breathing room around the signature hearts, spirals and linked rings.
      if ([0, 4, 8, 11, 12, 13, 15].indexOf(idx) !== -1) return;
      direct(b[0], function () {
        var bigLeft = idx % 4 === 1;
        firePeony(px(b[1]), hy(b[2]), U * b[3], b[4], { count: bigLeft ? 176 : 154, life: 1.72 + (idx % 3) * 0.06, gravity: 21, drag: 0.965, tail: 0.036 + (idx % 2) * 0.007, glow: 2.88, reflectColor: b[4][0] });
        firePeony(px(b[5]), hy(b[6]), U * b[7], b[8], { count: 150, life: 1.7 + ((idx + 1) % 3) * 0.06, gravity: 20, drag: 0.965, tail: 0.035, glow: 2.88, reflectColor: b[8][0] });
        if (idx % 3 === 0) {
          spawnPeony(px(0.24 + (idx % 5) * 0.13), hy(0.605), U * 0.10, { colors: [b[4][0], C.champagne, b[8][0], C.lilac], count: 98, life: 2.45, gravity: -2.1, drag: 0.951, speedMin: 0.54, speedMax: 1.0, tail: 0.019, glow: 2.92, twinkleChance: 0.35 });
        }
      });
    });

    // A milk-yellow baby dragon made of warm embers appears after the title fades.
    shapeRocket(8.48, 0.43, 0.50, 0.226, 0.72, [255, 225, 148], function (x, y) {
      spawnMilkDragon(x, y, U * 0.215);
    });

    // ----- Signature chapters inside the 30-second musical preview -----
    // 1) A brilliant five-pointed star blooms through the pastel shower.
    shapeRocket(11.88, 0.38, 0.50, 0.235, 0.72, [255, 210, 170], function (x, y) {
      spawnStar(x, y, U * 0.245, [C.gold, C.champagne, C.ivory, C.peach, C.rose], { count: 200, life: 1.94 });
    });
    // 2) A cool blue three-arm galaxy spins open.
    shapeRocket(14.53, 0.58, 0.50, 0.205, 0.72, [183, 231, 255], function (x, y) {
      spawnVortex(x, y, U * 0.25, [C.cyan, C.sky, C.aqua, C.lavender, C.violet, C.white], { arms: 3, count: 310, rotation: 0.25 });
    });
    // 3) Three interlocking neon rings.
    shapeRocket(16.72, 0.42, 0.49, 0.268, 0.71, [255, 225, 170], function (x, y) {
      spawnTripleRings(x, y, U * 0.205, [[C.gold, C.champagne, C.ivory], [C.rose, C.pink, C.peach], [C.aqua, C.cyan, C.sky]], {});
    });
    // 4) A golden teddy bear and a jewel-toned flower answer each other.
    shapeRocket(18.58, 0.20, 0.265, 0.305, 0.72, [255, 190, 206], function (x, y) {
      spawnBear(x, y, U * 0.165, [C.gold, C.peach, C.champagne, C.rose], { count: 218, life: 1.9 });
    });
    shapeRocket(18.72, 0.78, 0.735, 0.245, 0.72, [200, 193, 255], function (x, y) {
      spawnFlower(x, y, U * 0.19, [C.violet, C.lavender, C.lilac, C.rose, C.pink], [C.champagne, C.gold, C.ivory], { count: 232, petals: 5, life: 1.94 });
    });
    // 5) A champagne aurora galaxy.
    shapeRocket(20.68, 0.22, 0.335, 0.235, 0.72, [255, 221, 167], function (x, y) {
      spawnVortex(x, y, U * 0.24, [C.gold, C.champagne, C.ivory, C.peach, C.rose], { arms: 4, count: 316, rotation: -0.38 });
    });
    // A mint-violet spiral circles the right side as the finale begins.
    shapeRocket(25.03, 0.79, 0.83, 0.285, 0.70, [170, 255, 229], function (x, y) {
      spawnVortex(x, y, U * 0.15, [C.mint, C.aqua, C.sky, C.violet, C.lavender], { arms: 3, count: 220, rotation: 1.15 });
    });
    // A vivid pink blossom with a golden centre punctuates the flowering waves.
    shapeRocket(27.06, 0.49, 0.485, 0.245, 0.72, [255, 169, 195], function (x, y) {
      spawnFlower(x, y, U * 0.205, [C.hot, C.rose, C.pink, C.peach, C.lilac], [C.gold, C.champagne, C.ivory], { count: 238, petals: 5, life: 1.98 });
    });
    // Violet-cyan spiral on the right, then a final golden teddy bear on the left.
    shapeRocket(29.48, 0.67, 0.765, 0.255, 0.70, [212, 190, 255], function (x, y) {
      spawnVortex(x, y, U * 0.158, [C.violet, C.lavender, C.cyan, C.sky, C.white], { arms: 3, count: 224, rotation: 0.8 });
    });
    shapeRocket(30.94, 0.16, 0.24, 0.262, 0.72, [255, 221, 158], function (x, y) {
      spawnBear(x, y, U * 0.168, [C.gold, C.champagne, C.peach, C.ivory, C.rose], { count: 214, life: 1.9 });
    });

    // These tiny distant lifts remain as accents among the larger blossoms.
    rocketEvent(20.12, 0.165, 0.18, 0.495, 1.05, 'peony', U * 0.045, [C.champagne, C.gold, C.rose], { count: 38, life: 1.22, gravity: 18, drag: 0.963, tail: 0.026, glow: 2.9, reflect: false });
    rocketEvent(20.84, 0.82, 0.79, 0.38, 1.16, 'peony', U * 0.052, [C.lavender, C.rose, C.champagne], { count: 43, life: 1.34, gravity: 18, drag: 0.964, tail: 0.028, glow: 2.9, reflect: false });
    rocketEvent(21.55, 0.285, 0.30, 0.46, 1.08, 'peony', U * 0.044, [C.gold, C.peach, C.pink], { count: 37, life: 1.24, gravity: 18, drag: 0.963, tail: 0.026, glow: 2.9, reflect: false });
    rocketEvent(22.05, 0.68, 0.67, 0.35, 1.15, 'peony', U * 0.055, [C.violet, C.lavender, C.rose], { count: 46, life: 1.38, gravity: 18, drag: 0.964, tail: 0.028, glow: 2.9, reflect: false });

    // ----- Finale I: the ivory-gold overture and the lavender-rose hero bloom -----
    rocketEvent(22.21, 0.255, 0.405, 0.235, 0.93, 'chrys', U * 0.286, [C.ivory, C.champagne, C.gold, C.peach], { count: 306, life: 2.46, gravity: 34, drag: 0.973, tail: 0.07, glow: 2.7, reflectColor: C.champagne }, C.champagne);
    // add a soft warm pistil at the moment of the first big bloom
    at(23.14, function () {
      spawnPeony(px(0.405), hy(0.235), { radius: U * 0.108, colors: [C.ivory, C.white, C.gold, C.peach], count: 114, life: 1.58, gravity: 18, drag: 0.966, tail: 0.032, glow: 3.05 });
    });
    direct(23.72, function () {
      firePeony(px(0.155), hy(0.282), U * 0.143, [C.lavender, C.violet, C.lilac, C.ivory], { count: 148, life: 1.76, gravity: 21, drag: 0.965, tail: 0.036, glow: 2.9, reflectColor: C.lavender });
      firePeony(px(0.842), hy(0.298), U * 0.148, [C.rose, C.pink, C.peach, C.champagne], { count: 152, life: 1.78, gravity: 21, drag: 0.965, tail: 0.036, glow: 2.9 });
    });
    direct(24.08, function () {
      firePeony(px(0.51), hy(0.383), U * 0.088, [C.champagne, C.gold, C.rose, C.ivory], { count: 92, life: 1.45, gravity: 19, drag: 0.964, tail: 0.03, glow: 2.95, reflect: false });
    });
    rocketEvent(23.66, 0.615, 0.552, 0.235, 1.14, 'chrys', U * 0.338, [C.lavender, C.violet, C.pink, C.rose, C.lilac], { count: 438, life: 2.86, gravity: 33, drag: 0.9728, tail: 0.073, glow: 2.72, sizeMin: 1.05, sizeMax: 1.88, reflectColor: C.violet }, C.violet);
    at(24.80, function () {
      spawnPeony(px(0.552), hy(0.235), { radius: U * 0.165, colors: [C.white, C.sky, C.blue, C.aqua, C.ivory], count: 184, life: 1.75, gravity: 17, drag: 0.969, tail: 0.043, glow: 3.1, speedMin: 0.76, speedMax: 1.03 });
      spawnRing(px(0.552), hy(0.235), { radius: U * 0.094, colors: [C.aqua, C.cyan, C.white, C.sky], count: 96, tilt: 0.83, rotation: -0.34, life: 1.52, drag: 0.961, gravity: 9, tail: 0.043, glow: 3.0 });
    });

    // ----- Finale II: flowering waves on every side of the sky -----
    direct(25.28, function () {
      firePeony(px(0.128), hy(0.315), U * 0.135, [C.pink, C.rose, C.hot, C.gold], { count: 142, life: 1.7, gravity: 22, drag: 0.965, tail: 0.035, glow: 2.9 });
      fireRing(px(0.893), hy(0.438), U * 0.103, [C.mint, C.aqua, C.cyan, C.white], { count: 106, tilt: 0.88, rotation: 0.24, life: 1.44, drag: 0.957, gravity: 11, tail: 0.039, glow: 3.0 });
    });
    direct(25.61, function () {
      fireChrys(px(0.245), hy(0.275), U * 0.228, [C.violet, C.royal, C.blue, C.lavender], { count: 236, life: 2.28, gravity: 31, drag: 0.9725, tail: 0.066, glow: 2.72 });
      firePeony(px(0.744), hy(0.247), U * 0.211, [C.gold, C.champagne, C.peach, C.ivory], { count: 224, life: 1.98, gravity: 22, drag: 0.966, tail: 0.043, glow: 2.95, reflectColor: C.gold });
    });
    direct(25.93, function () {
      firePeony(px(0.525), hy(0.337), U * 0.11, [C.hot, C.rose, C.champagne, C.lilac], { count: 114, life: 1.55, gravity: 20, drag: 0.965, tail: 0.032, glow: 2.95 });
    });
    direct(26.20, function () {
      fireChrys(px(0.678), hy(0.243), U * 0.207, [C.rose, C.pink, C.hot, C.peach, C.gold], { count: 220, life: 2.2, gravity: 30, drag: 0.972, tail: 0.064, glow: 2.72 });
      firePeony(px(0.115), hy(0.31), U * 0.17, [C.cyan, C.sky, C.blue, C.aqua], { count: 166, life: 1.84, gravity: 22, drag: 0.965, tail: 0.038, glow: 2.9 });
    });
    direct(26.50, function () {
      firePeony(px(0.493), hy(0.249), U * 0.098, [C.gold, C.champagne, C.ivory, C.rose], { count: 104, life: 1.5, gravity: 19, drag: 0.965, tail: 0.03, glow: 2.97 });
    });
    direct(26.76, function () {
      fireChrys(px(0.375), hy(0.197), U * 0.232, [C.lavender, C.lilac, C.violet, C.ivory], { count: 232, life: 2.25, gravity: 30, drag: 0.9722, tail: 0.065, glow: 2.74, reflectColor: C.lavender });
      firePeony(px(0.622), hy(0.342), U * 0.154, [C.peach, C.rose, C.gold, C.champagne], { count: 154, life: 1.76, gravity: 22, drag: 0.965, tail: 0.036, glow: 2.9 });
    });
    direct(27.06, function () {
      firePeony(px(0.855), hy(0.235), U * 0.206, [C.violet, C.blue, C.lavender, C.rose], { count: 212, life: 2.0, gravity: 22, drag: 0.966, tail: 0.042, glow: 2.92 });
      firePeony(px(0.172), hy(0.326), U * 0.157, [C.pink, C.rose, C.gold, C.hot], { count: 154, life: 1.78, gravity: 22, drag: 0.965, tail: 0.036, glow: 2.9 });
    });
    direct(27.37, function () {
      fireChrys(px(0.275), hy(0.285), U * 0.238, [C.gold, C.champagne, C.peach, C.ivory], { count: 246, life: 2.34, gravity: 34, drag: 0.9728, tail: 0.07, glow: 2.7, reflectColor: C.gold });
      firePeony(px(0.522), hy(0.188), U * 0.164, [C.ivory, C.sky, C.blue, C.white], { count: 166, life: 1.82, gravity: 19, drag: 0.966, tail: 0.04, glow: 2.95 });
      firePeony(px(0.792), hy(0.329), U * 0.176, [C.rose, C.pink, C.peach, C.lavender], { count: 178, life: 1.9, gravity: 22, drag: 0.965, tail: 0.039, glow: 2.9 });
    });
    direct(27.68, function () {
      fireRing(px(0.09), hy(0.447), U * 0.092, [C.mint, C.aqua, C.cyan, C.white], { count: 100, tilt: 0.83, rotation: 0.1, life: 1.42, drag: 0.957, gravity: 10, tail: 0.037, glow: 3.0 });
      firePeony(px(0.46), hy(0.37), U * 0.09, [C.champagne, C.rose, C.peach, C.gold], { count: 88, life: 1.43, gravity: 19, drag: 0.965, tail: 0.03, glow: 2.95 });
    });
    direct(27.92, function () {
      fireChrys(px(0.602), hy(0.26), U * 0.257, [C.violet, C.rose, C.pink, C.lavender, C.hot], { count: 268, life: 2.4, gravity: 32, drag: 0.9728, tail: 0.068, glow: 2.72, reflectColor: C.rose });
      spawnPeony(px(0.602), hy(0.26), { radius: U * 0.1, colors: [C.champagne, C.gold, C.ivory], count: 116, life: 1.55, gravity: 18, drag: 0.966, tail: 0.03, glow: 3.0 });
    });
    direct(28.19, function () {
      firePeony(px(0.13), hy(0.37), U * 0.118, [C.lavender, C.violet, C.blue, C.champagne], { count: 122, life: 1.62, gravity: 21, drag: 0.965, tail: 0.033, glow: 2.9 });
      firePeony(px(0.89), hy(0.36), U * 0.132, [C.peach, C.rose, C.gold, C.hot], { count: 134, life: 1.68, gravity: 21, drag: 0.965, tail: 0.034, glow: 2.9 });
    });
    direct(28.39, function () {
      fireChrys(px(0.315), hy(0.196), U * 0.197, [C.champagne, C.gold, C.ivory, C.peach], { count: 208, life: 2.12, gravity: 30, drag: 0.972, tail: 0.064, glow: 2.74, reflectColor: C.champagne });
      firePeony(px(0.73), hy(0.357), U * 0.145, [C.mint, C.aqua, C.sky, C.gold], { count: 148, life: 1.73, gravity: 21, drag: 0.965, tail: 0.035, glow: 2.9 });
    });
    direct(28.66, function () {
      firePeony(px(0.15), hy(0.324), U * 0.17, [C.hot, C.rose, C.pink, C.gold], { count: 170, life: 1.87, gravity: 22, drag: 0.965, tail: 0.039, glow: 2.92 });
      firePeony(px(0.852), hy(0.272), U * 0.181, [C.blue, C.lavender, C.violet, C.sky], { count: 182, life: 1.92, gravity: 22, drag: 0.966, tail: 0.04, glow: 2.92 });
    });
    direct(28.96, function () {
      fireChrys(px(0.50), hy(0.222), U * 0.302, [C.gold, C.champagne, C.peach, C.ivory, C.rose], { count: 382, life: 2.58, gravity: 34, drag: 0.973, tail: 0.071, glow: 2.7, sizeMin: 1.05, sizeMax: 1.86, reflectColor: C.gold });
      spawnPeony(px(0.50), hy(0.222), { radius: U * 0.117, colors: [C.rose, C.pink, C.champagne, C.white], count: 136, life: 1.68, gravity: 18, drag: 0.967, tail: 0.035, glow: 3.05 });
    });

    // ----- Finale III: gold, magenta, cyan and violet braid together -----
    direct(29.29, function () {
      firePeony(px(0.168), hy(0.293), U * 0.192, [C.hot, C.rose, C.pink, C.gold], { count: 190, life: 1.95, gravity: 22, drag: 0.966, tail: 0.042, glow: 2.95 });
      fireChrys(px(0.824), hy(0.283), U * 0.19, [C.violet, C.lavender, C.royal, C.blue], { count: 194, life: 2.17, gravity: 30, drag: 0.972, tail: 0.063, glow: 2.75 });
      firePeony(px(0.93), hy(0.445), U * 0.094, [C.cyan, C.aqua, C.sky, C.white], { count: 102, life: 1.52, gravity: 19, drag: 0.965, tail: 0.034, glow: 2.95 });
    });
    direct(29.63, function () {
      firePeony(px(0.674), hy(0.252), U * 0.195, [C.champagne, C.rose, C.peach, C.gold, C.lilac], { count: 196, life: 1.98, gravity: 22, drag: 0.966, tail: 0.042, glow: 2.94 });
      firePeony(px(0.39), hy(0.345), U * 0.146, [C.lavender, C.violet, C.rose, C.pink], { count: 148, life: 1.76, gravity: 21, drag: 0.965, tail: 0.036, glow: 2.9 });
    });
    direct(30.0, function () {
      fireChrys(px(0.50), hy(0.252), U * 0.323, [C.hot, C.rose, C.pink, C.gold, C.lavender], { count: 402, life: 2.6, gravity: 33, drag: 0.973, tail: 0.072, glow: 2.72, sizeMin: 1.05, sizeMax: 1.88, reflectColor: C.rose });
      spawnPeony(px(0.50), hy(0.252), { radius: U * 0.183, colors: [C.gold, C.champagne, C.aqua, C.ivory], count: 206, life: 1.88, gravity: 18, drag: 0.968, tail: 0.043, glow: 3.05 });
      spawnPeony(px(0.50), hy(0.252), { radius: U * 0.075, colors: [C.white, C.ivory, C.gold], count: 92, life: 1.38, gravity: 15, drag: 0.965, tail: 0.03, glow: 3.1 });
    });
    direct(30.31, function () {
      fireChrys(px(0.17), hy(0.295), U * 0.192, [C.lavender, C.violet, C.lilac, C.rose], { count: 190, life: 2.16, gravity: 29, drag: 0.972, tail: 0.062, glow: 2.75 });
      fireRing(px(0.846), hy(0.436), U * 0.113, [C.aqua, C.mint, C.cyan, C.white], { count: 112, tilt: 0.88, rotation: -0.17, life: 1.46, drag: 0.957, gravity: 11, tail: 0.04, glow: 3.0 });
    });
    direct(30.60, function () {
      fireChrys(px(0.704), hy(0.214), U * 0.239, [C.gold, C.ivory, C.champagne, C.peach], { count: 250, life: 2.34, gravity: 33, drag: 0.9728, tail: 0.069, glow: 2.7, reflectColor: C.gold });
      firePeony(px(0.37), hy(0.335), U * 0.137, [C.sky, C.cyan, C.blue, C.lavender], { count: 138, life: 1.68, gravity: 21, drag: 0.965, tail: 0.035, glow: 2.9 });
    });
    direct(30.83, function () {
      firePeony(px(0.30), hy(0.255), U * 0.181, [C.violet, C.royal, C.lavender, C.pink], { count: 180, life: 1.92, gravity: 22, drag: 0.966, tail: 0.04, glow: 2.92 });
      firePeony(px(0.87), hy(0.318), U * 0.168, [C.rose, C.peach, C.gold, C.champagne], { count: 168, life: 1.84, gravity: 21, drag: 0.965, tail: 0.037, glow: 2.9 });
      spawnPeony(px(0.11), hy(0.59), U * 0.112, { colors: [C.rose, C.gold, C.aqua, C.violet], count: 113, life: 2.7, gravity: -2.2, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
    });

    // ----- Finale IV: a full-sky rainbow wave, then the huge closing flower -----
    direct(31.06, function () {
      firePeony(px(0.10), hy(0.35), U * 0.16, [C.pink, C.rose, C.hot, C.champagne], { count: 164, life: 1.82, gravity: 22, drag: 0.965, tail: 0.037, glow: 2.9 });
      fireChrys(px(0.25), hy(0.225), U * 0.19, [C.gold, C.champagne, C.peach, C.rose], { count: 188, life: 2.12, gravity: 29, drag: 0.972, tail: 0.062, glow: 2.74 });
      firePeony(px(0.39), hy(0.37), U * 0.15, [C.aqua, C.cyan, C.mint, C.sky], { count: 152, life: 1.76, gravity: 21, drag: 0.965, tail: 0.036, glow: 2.9 });
      fireChrys(px(0.525), hy(0.192), U * 0.21, [C.lilac, C.violet, C.rose, C.lavender], { count: 208, life: 2.18, gravity: 30, drag: 0.972, tail: 0.063, glow: 2.75 });
      firePeony(px(0.66), hy(0.324), U * 0.16, [C.rose, C.pink, C.peach, C.gold], { count: 162, life: 1.8, gravity: 21, drag: 0.965, tail: 0.036, glow: 2.9 });
      fireChrys(px(0.80), hy(0.252), U * 0.202, [C.champagne, C.gold, C.ivory, C.peach], { count: 204, life: 2.15, gravity: 29, drag: 0.972, tail: 0.063, glow: 2.74 });
      firePeony(px(0.915), hy(0.40), U * 0.13, [C.blue, C.sky, C.cyan, C.ivory], { count: 132, life: 1.68, gravity: 20, drag: 0.965, tail: 0.035, glow: 2.9 });
    });
    direct(31.37, function () {
      firePeony(px(0.195), hy(0.27), U * 0.16, [C.gold, C.peach, C.champagne, C.rose], { count: 160, life: 1.8, gravity: 21, drag: 0.965, tail: 0.037, glow: 2.9 });
      firePeony(px(0.49), hy(0.36), U * 0.142, [C.violet, C.blue, C.lavender, C.pink], { count: 142, life: 1.72, gravity: 21, drag: 0.965, tail: 0.035, glow: 2.9 });
      firePeony(px(0.725), hy(0.17), U * 0.15, [C.pink, C.rose, C.hot, C.champagne], { count: 150, life: 1.75, gravity: 21, drag: 0.965, tail: 0.036, glow: 2.9 });
      firePeony(px(0.895), hy(0.295), U * 0.145, [C.aqua, C.gold, C.sky, C.peach], { count: 142, life: 1.72, gravity: 21, drag: 0.965, tail: 0.035, glow: 2.9 });
      spawnPeony(px(0.45), hy(0.605), U * 0.105, { colors: [C.aqua, C.rose, C.gold, C.lilac], count: 106, life: 2.65, gravity: -2.1, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
      spawnPeony(px(0.78), hy(0.605), U * 0.11, { colors: [C.champagne, C.pink, C.violet, C.mint], count: 110, life: 2.68, gravity: -2.1, drag: 0.951, speedMin: 0.52, speedMax: 1.0, tail: 0.02, glow: 3.0, twinkleChance: 0.36 });
    });
    direct(31.67, function () {
      fireChrys(px(0.212), hy(0.302), U * 0.197, [C.hot, C.rose, C.pink, C.gold], { count: 196, life: 2.18, gravity: 29, drag: 0.972, tail: 0.064, glow: 2.75 });
      fireChrys(px(0.505), hy(0.238), U * 0.268, [C.ivory, C.champagne, C.gold, C.rose, C.ivory], { count: 296, life: 2.46, gravity: 33, drag: 0.973, tail: 0.07, glow: 2.72, reflectColor: C.champagne });
      fireChrys(px(0.792), hy(0.278), U * 0.211, [C.violet, C.blue, C.lavender, C.sky], { count: 210, life: 2.22, gravity: 30, drag: 0.972, tail: 0.065, glow: 2.75 });
    });
    direct(32.07, function () {
      fireChrys(px(0.50), hy(0.262), U * 0.334, [C.gold, C.champagne, C.rose, C.pink, C.peach], { count: 410, life: 2.62, gravity: 34, drag: 0.973, tail: 0.073, glow: 2.72, sizeMin: 1.05, sizeMax: 1.88, reflectColor: C.rose });
      spawnPeony(px(0.50), hy(0.262), { radius: U * 0.168, colors: [C.ivory, C.aqua, C.sky, C.lavender], count: 184, life: 1.78, gravity: 18, drag: 0.968, tail: 0.041, glow: 3.05 });
    });
    direct(32.39, function () {
      firePeony(px(0.12), hy(0.30), U * 0.134, [C.rose, C.gold, C.pink, C.champagne], { count: 136, life: 1.68, gravity: 21, drag: 0.965, tail: 0.034, glow: 2.9 });
      firePeony(px(0.31), hy(0.38), U * 0.12, [C.lavender, C.violet, C.blue, C.rose], { count: 122, life: 1.6, gravity: 20, drag: 0.965, tail: 0.033, glow: 2.88 });
      firePeony(px(0.69), hy(0.39), U * 0.125, [C.aqua, C.cyan, C.gold, C.mint], { count: 126, life: 1.62, gravity: 20, drag: 0.965, tail: 0.033, glow: 2.9 });
      firePeony(px(0.89), hy(0.30), U * 0.135, [C.hot, C.peach, C.champagne, C.rose], { count: 138, life: 1.68, gravity: 21, drag: 0.965, tail: 0.034, glow: 2.9 });
    });
    // The closing supernova: wide gold crown, rose heart, blue-white core.
    direct(32.76, function () {
      fireWillow(px(0.50), hy(0.243), U * 0.365, [C.gold, C.champagne, C.ivory, C.peach], { count: 466, life: 3.0, gravity: 39, drag: 0.9732, tail: 0.085, glow: 2.78, sizeMin: 1.08, sizeMax: 1.95, reflectColor: C.gold });
      spawnChrys(px(0.50), hy(0.243), { radius: U * 0.222, colors: [C.hot, C.rose, C.pink, C.lavender, C.champagne], count: 224, life: 2.36, gravity: 29, drag: 0.972, tail: 0.065, glow: 2.8 });
      spawnPeony(px(0.50), hy(0.243), { radius: U * 0.125, colors: [C.white, C.sky, C.aqua, C.blue, C.lavender], count: 154, life: 1.62, gravity: 16, drag: 0.968, tail: 0.038, glow: 3.1 });
    });

    // Afterglow: a few late flares while the title begins to gather.
    direct(33.45, function () {
      firePeony(px(0.24), hy(0.265), U * 0.158, [C.rose, C.gold, C.champagne, C.pink], { count: 154, life: 1.82, gravity: 24, drag: 0.966, tail: 0.042, glow: 2.9 });
      firePeony(px(0.782), hy(0.28), U * 0.172, [C.violet, C.lavender, C.blue, C.ivory], { count: 168, life: 1.9, gravity: 24, drag: 0.966, tail: 0.043, glow: 2.9 });
    });
    direct(33.90, function () {
      firePeony(px(0.49), hy(0.37), U * 0.122, [C.champagne, C.gold, C.peach, C.ivory], { count: 124, life: 1.64, gravity: 22, drag: 0.965, tail: 0.038, glow: 2.9 });
    });
    // Resolution on the final D-major chord at 34.80: one last golden fountain of light.
    direct(34.80, function () {
      fireWillow(px(0.50), hy(0.235), U * 0.275, [C.gold, C.champagne, C.ivory, C.peach], { count: 320, life: 3.3, gravity: 42, drag: 0.9735, tail: 0.09, glow: 2.75, sizeMin: 1.05, sizeMax: 1.86, reflectColor: C.gold });
      spawnPeony(px(0.50), hy(0.235), { radius: U * 0.095, colors: [C.rose, C.champagne, C.ivory], count: 106, life: 1.75, gravity: 17, drag: 0.967, tail: 0.036, glow: 3.0 });
    });
    direct(36.05, function () {
      firePeony(px(0.125), hy(0.32), U * 0.11, [C.violet, C.lavender, C.champagne], { count: 108, life: 1.72, gravity: 22, drag: 0.965, tail: 0.038, glow: 2.86, reflect: false });
      firePeony(px(0.875), hy(0.315), U * 0.116, [C.rose, C.champagne, C.peach], { count: 112, life: 1.76, gravity: 22, drag: 0.965, tail: 0.038, glow: 2.86, reflect: false });
    });

    events.sort(function (a, b) { return a.t - b.t; });
  }

  // ---------------------------------------------------------------------------
  // Simulation
  // ---------------------------------------------------------------------------
  function resetEngine() {
    engine.particles.length = 0;
    engine.rockets.length = 0;
    engine.texts.length = 0;
    engine.glows.length = 0;
    engine.reflections.length = 0;
    engine.time = 0;
    engine.eventIndex = 0;
    engine.ribbonLast = 0;
    engine.arriving = false;
    engineRng = mulberry32(20270101);
  }

  var ribbonP = [
    [0.342, 0.996], [0.405, 0.675], [0.102, 0.328], [0.289, 0.083]
  ];
  function ribbonPoint(t) {
    var mt = 1 - t;
    var a = mt * mt * mt, b = 3 * mt * mt * t, c = 3 * mt * t * t, d = t * t * t;
    var x = a * ribbonP[0][0] + b * ribbonP[1][0] + c * ribbonP[2][0] + d * ribbonP[3][0];
    var y = a * ribbonP[0][1] + b * ribbonP[1][1] + c * ribbonP[2][1] + d * ribbonP[3][1];
    return { x: W * x, y: horizon * y };
  }
  function ribbonTangent(t) {
    var mt = 1 - t;
    var dx = 3 * mt * mt * (ribbonP[1][0] - ribbonP[0][0]) + 6 * mt * t * (ribbonP[2][0] - ribbonP[1][0]) + 3 * t * t * (ribbonP[3][0] - ribbonP[2][0]);
    var dy = 3 * mt * mt * (ribbonP[1][1] - ribbonP[0][1]) + 6 * mt * t * (ribbonP[2][1] - ribbonP[1][1]) + 3 * t * t * (ribbonP[3][1] - ribbonP[2][1]);
    var len = Math.sqrt(dx * dx + dy * dy) || 1;
    return { x: dx / len, y: dy / len };
  }
  function emitRibbon(time) {
    if (time < RIBBON_START) return;
    var raw = clamp((time - RIBBON_START) / RIBBON_TRAVEL, 0, 1);
    var p = easeInOutSine(raw);
    if (p <= engine.ribbonLast) return;
    var delta = p - engine.ribbonLast;
    var density = 1450 * Q;
    var n = Math.floor(delta * density);
    for (var i = 0; i < n; i++) {
      var q = lerp(engine.ribbonLast, p, (i + rr(0.1, 0.9)) / Math.max(1, n));
      var pos = ribbonPoint(q);
      var tan = ribbonTangent(q);
      var nx = -tan.y, ny = tan.x;
      var width = U * (0.005 + 0.018 * Math.sin(Math.PI * q));
      var off = gaussian() * width;
      var rgb = pick([C.gold, C.gold, C.champagne, C.champagne, C.ivory, C.peach]);
      var speedN = gaussian() * U * 0.011;
      var speedT = rr(-0.018, 0.032) * U;
      var life = rr(1.9, 4.8);
      engine.particles.push(baseParticle(pos.x + nx * off, pos.y + ny * off, nx * speedN + tan.x * speedT, ny * speedN + tan.y * speedT, rgb, {
        life: life, drag: 0.992, gravity: rr(2.5, 10), size: rr(0.74, 1.42), tail: 0, glow: rr(1.35, 3.15), tw: rr(0.25, 0.78), fadeIn: 0.1
      }));
    }
    // Bright little motes peel away from the crest like sparks from a brush.
    var loose = Math.floor(delta * 155 * Q);
    for (var j = 0; j < loose; j++) {
      var q2 = lerp(engine.ribbonLast, p, rr(0.65, 1));
      var p2 = ribbonPoint(q2), t2 = ribbonTangent(q2), n2x = -t2.y, n2y = t2.x;
      var side = (rnd() < 0.5 ? -1 : 1) * rr(U * 0.012, U * 0.083);
      var rgb2 = pick([C.gold, C.champagne, C.ivory, C.peach]);
      var life2 = rr(1.35, 3.3);
      engine.particles.push(baseParticle(p2.x + n2x * side, p2.y + n2y * side, n2x * rr(-0.036, 0.036) * U + t2.x * rr(0.006, 0.042) * U, n2y * rr(-0.036, 0.036) * U + t2.y * rr(0.006, 0.042) * U - U * 0.012, rgb2, {
        life: life2, drag: 0.991, gravity: rr(7, 17), size: rr(0.85, 1.55), tail: rr(0.02, 0.045), glow: rr(2.1, 3.5), tw: rr(0.35, 0.8), fadeIn: 0.055
      }));
    }
    engine.ribbonLast = p;
  }

  function updateParticles(dt) {
    var arr = engine.particles;
    for (var i = arr.length - 1; i >= 0; i--) {
      var p = arr[i];
      p.age += dt;
      if (p.age >= p.life) {
        arr[i] = arr[arr.length - 1];
        arr.pop();
        continue;
      }
      var k = Math.pow(p.drag, dt * 60);
      p.vx *= k;
      p.vy = p.vy * k + p.gravity * dt;
      p.x += p.vx * dt;
      p.y += p.vy * dt;
      if (p.y > H + 40 || p.x < -100 || p.x > W + 100) {
        arr[i] = arr[arr.length - 1];
        arr.pop();
      }
    }
  }

  function updateRockets(dt) {
    for (var i = engine.rockets.length - 1; i >= 0; i--) {
      var r = engine.rockets[i];
      r.age += dt;
      var p = clamp(r.age / r.duration, 0, 1);
      var e = 1 - Math.pow(1 - p, 1.72);
      var oldX = r.x, oldY = r.y;
      r.x = lerp(r.sx, r.tx, e) + Math.sin(Math.PI * e) * r.curve;
      r.y = lerp(r.sy, r.ty, e);
      r.carry += dt * (lightMode ? 76 : 118) * Math.max(lightMode ? 0.78 : 0.94, Q);
      while (r.carry >= 1) {
        r.carry -= 1;
        var jitter = rr(-0.5, 0.5) * U * 0.008;
        var trailRgb = rnd() < 0.3 ? C.champagne : r.rgb;
        var tp = baseParticle(r.x + jitter, r.y + rr(-1, 3), rr(-0.018, 0.018) * U - r.curve * dt * 0.25, rr(0.006, 0.038) * U, trailRgb, {
          life: rr(0.34, 0.82), drag: 0.962, gravity: rr(8, 18), size: rr(0.72, 1.22), tail: rr(0.025, 0.055), glow: rr(1.9, 2.95), tw: rr(0.15, 0.55), fadeIn: 0.02
        });
        engine.particles.push(tp);
      }
      if (p >= 1) {
        r.x = r.tx; r.y = r.ty;
        engine.rockets.splice(i, 1);
        if (r.onDone) {
          engine.arriving = true;
          r.onDone(r.tx, r.ty);
          engine.arriving = false;
        }
      }
    }
  }

  function processEvents(time) {
    while (engine.eventIndex < events.length && events[engine.eventIndex].t <= time + 1e-7) {
      var ev = events[engine.eventIndex++];
      engine.time = ev.t;
      ev.fn();
    }
    engine.time = time;
  }

  function advance(dt, time) {
    engine.time = time;
    processEvents(time);
    emitRibbon(time);
    updateRockets(dt);
    updateParticles(dt);
    engine.time = time;
  }

  function simulateTo(time) {
    resetEngine();
    var dt = 1 / 60;
    var t = 0;
    var guard = 0;
    while (t + dt < time && guard++ < 4000) {
      t += dt;
      advance(dt, t);
    }
    if (time > t) advance(Math.max(0.00001, time - t), time);
    engine.time = time;
  }

  // ---------------------------------------------------------------------------
  // Rendering
  // ---------------------------------------------------------------------------
  function drawStars(time) {
    for (var i = 0; i < stars.length; i++) {
      var s = stars[i];
      if (!s.twinkle) continue;
      var glow = 0.58 + 0.42 * Math.sin(time * s.speed + s.phase);
      ctx.globalAlpha = s.a * glow;
      ctx.fillStyle = rgbCss(s.color);
      ctx.beginPath(); ctx.arc(s.x, s.y, s.r * (0.85 + glow * 0.25), 0, TAU); ctx.fill();
    }
  }

  function drawShore(time) {
    ctx.globalCompositeOperation = 'lighter';
    ctx.lineCap = 'round';
    // Candlelit castle windows breathe gently and leave little shards of gold on the lake.
    for (var wi = 0; wi < castleWindows.length; wi++) {
      var win = castleWindows[wi];
      var breathe = 0.52 + 0.48 * Math.sin(time * win.speed + win.phase);
      var ws = Math.max(win.w * 1.65, win.h * 0.72, U * 0.0105);
      ctx.globalAlpha = win.alpha * (0.36 + 0.64 * breathe);
      ctx.drawImage(glowSprite(win.rgb), win.x - ws, win.y - ws, ws * 2, ws * 2);
      var wy = horizon + (horizon - win.y) * 0.70 + Math.sin(time * 1.9 + win.phase) * Math.max(0.8, lakeH * 0.006);
      ctx.globalAlpha = win.alpha * (0.20 + 0.34 * breathe);
      ctx.strokeStyle = rgbCss(win.rgb);
      ctx.lineWidth = Math.max(0.65, win.w * 0.30);
      ctx.beginPath();
      ctx.moveTo(win.x - ws * (0.52 + 0.22 * breathe), wy);
      ctx.lineTo(win.x + ws * (0.52 + 0.22 * breathe), wy);
      ctx.stroke();
    }
    for (var i = 0; i < lights.length; i++) {
      var l = lights[i];
      var flick = 0.58 + 0.42 * Math.sin(time * l.speed + l.phase);
      var flick2 = 0.72 + 0.28 * Math.sin(time * l.speed * 1.73 + l.phase * 1.31);
      ctx.globalAlpha = l.alpha * flick;
      ctx.fillStyle = rgbCss(l.rgb);
      ctx.beginPath(); ctx.arc(l.x, l.y, l.r, 0, TAU); ctx.fill();
      // Broken vertical glints underneath each lamp.
      var len = l.len * (0.64 + 0.36 * flick2);
      var segments = 4;
      ctx.strokeStyle = rgbCss(l.rgb);
      ctx.lineWidth = Math.max(0.55, l.r * 0.72);
      for (var s = 0; s < segments; s++) {
        var f = s / segments;
        var y0 = horizon + 2.3 + len * f + Math.sin(time * 0.8 + l.phase + s) * 0.8;
        var seg = len / segments * (0.32 + 0.5 * flick2);
        ctx.globalAlpha = l.alpha * flick2 * (0.20 - f * 0.145);
        ctx.beginPath();
        ctx.moveTo(l.x + l.drift * f, y0);
        ctx.lineTo(l.x + l.drift * (f + 0.18) + Math.sin(time * 1.5 + l.phase + s) * 0.8, y0 + seg);
        ctx.stroke();
      }
    }
  }

  function drawAmbientGlows(time) {
    ctx.globalCompositeOperation = 'lighter';
    for (var i = 0; i < engine.glows.length; i++) {
      var g = engine.glows[i];
      var age = time - g.start;
      if (age < 0 || age > 4.4) continue;
      var intensity = (1 - Math.exp(-age * 7)) * Math.exp(-age * 0.93) * g.strength;
      if (intensity < 0.012) continue;
      var rad = Math.max(g.radius * 1.85, U * 0.2) + age * U * 0.14;
      ctx.globalAlpha = Math.min(0.32, intensity * 0.205);
      var sprite = glowSprite(g.rgb);
      ctx.drawImage(sprite, g.x - rad * 1.24, horizon * 0.78 - rad * 0.64, rad * 2.48, rad * 1.28);
    }
  }

  function drawReflections(time) {
    ctx.globalCompositeOperation = 'lighter';
    for (var i = 0; i < engine.reflections.length; i++) {
      var r = engine.reflections[i];
      var age = time - r.start;
      if (age < 0 || age > r.duration) continue;
      var intensity = (1 - Math.exp(-age * 5.2)) * Math.exp(-age * (0.46 + (1 - r.strength) * 0.22)) * r.strength;
      if (intensity < 0.012) continue;
      var sprite = glowSprite(r.rgb);
      var baseW = Math.max(r.radius * 1.55, U * 0.105);
      var haloAlpha = Math.min(0.2, intensity * 0.12);
      ctx.globalAlpha = haloAlpha;
      ctx.drawImage(sprite, r.x - baseW * 1.8, horizon - lakeH * 0.065, baseW * 3.6, lakeH * 1.02);
      // Rippling horizontal plates of reflected colour.
      var rows = lakeH < 200 ? 12 : 16;
      var color = rgbCss(r.rgb);
      ctx.strokeStyle = color;
      ctx.lineCap = 'round';
      for (var k = 0; k < rows; k++) {
        var f = (k + 0.5) / rows;
        var depth = Math.pow(f, 1.38);
        var wave = 0.5 + 0.5 * Math.sin(time * (2.3 + f * 2.2) + r.wobble + k * 1.47);
        var wave2 = 0.5 + 0.5 * Math.sin(time * (4.7 + f * 2.7) + r.wobble * 1.7 + k * 2.61);
        var y = horizon + 3 + depth * lakeH * 0.88 + Math.sin(time * 1.4 + k * 1.1 + r.wobble) * (0.6 + f * 1.4);
        var width = baseW * (0.36 + f * 1.72) * (0.50 + 0.38 * wave + 0.13 * wave2);
        var xshift = Math.sin(time * 0.9 + r.wobble + k * 1.7) * baseW * (0.05 + f * 0.09);
        var alpha = intensity * (0.30 / (1 + f * 2.8)) * (0.42 + 0.58 * wave);
        ctx.globalAlpha = Math.max(0.008, alpha);
        ctx.lineWidth = Math.max(0.65, (1.25 - f * 0.72) * (0.72 + 0.38 * wave2));
        ctx.beginPath();
        ctx.moveTo(r.x - width * 0.5 + xshift, y);
        ctx.lineTo(r.x + width * 0.5 + xshift, y);
        ctx.stroke();
      }
    }
  }

  function drawRibbon(time) {
    if (time < RIBBON_START) return;
    var raw = clamp((time - RIBBON_START) / RIBBON_TRAVEL, 0, 1);
    var head = easeInOutSine(raw);
    if (head <= 0.0002) return;
    var N = 176;
    ctx.lineCap = 'round';
    // Three luminous layers: wide amber halo, warm body, white-gold hot centre.
    var passes = [
      { w: U * 0.022, rgb: [255, 147, 58], gain: 0.062 },
      { w: U * 0.010, rgb: [255, 190, 88], gain: 0.135 },
      { w: U * 0.0044, rgb: [255, 239, 190], gain: 0.39 }
    ];
    for (var pass = 0; pass < passes.length; pass++) {
      var pd = passes[pass];
      ctx.strokeStyle = rgbCss(pd.rgb);
      for (var i = 1; i <= N; i++) {
        var q1 = (i - 1) / N * head;
        var q2 = i / N * head;
        if (q2 > head) q2 = head;
        if (q2 <= q1) continue;
        var emittedAt = RIBBON_START + RIBBON_TRAVEL * Math.asin(q1 * 2 - 1) / Math.PI; // inverse of eased progress (for q in [0,1])
        // asin maps only approximately for easeInOutSine? exact inverse: acos(1-2q)/pi
        emittedAt = RIBBON_START + RIBBON_TRAVEL * Math.acos(1 - 2 * q1) / Math.PI;
        var age = Math.max(0, time - emittedAt);
        var fade = Math.min(1, age / 0.12 + 0.2) * Math.exp(-Math.max(0, age - 0.45) / 3.35);
        var nearHead = Math.exp(-Math.max(0, time - emittedAt) * 1.8);
        var alpha = pd.gain * fade * (0.76 + 0.62 * nearHead);
        if (alpha < 0.004) continue;
        var a = ribbonPoint(q1), b = ribbonPoint(q2);
        var taper = 0.68 + 0.52 * Math.sin(Math.PI * clamp(q1 / Math.max(head, 0.001), 0, 1));
        ctx.globalAlpha = Math.min(1, alpha);
        ctx.lineWidth = pd.w * taper * (0.82 + 0.24 * nearHead);
        ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
      }
    }
    // A luminous brush tip while the stroke is still travelling.
    if (raw < 1) {
      var hp = ribbonPoint(head);
      var pul = 0.88 + 0.12 * Math.sin(time * 17);
      var hg = glowSprite([255, 234, 179]);
      var hr = U * 0.032 * pul;
      ctx.globalAlpha = 0.84;
      ctx.drawImage(hg, hp.x - hr, hp.y - hr, hr * 2, hr * 2);
      ctx.globalAlpha = 0.54;
      ctx.drawImage(glowSprite(C.gold), hp.x - hr * 2.1, hp.y - hr * 2.1, hr * 4.2, hr * 4.2);
    }
  }

  function drawParticles() {
    var arr = engine.particles;
    if (!arr.length) return;
    ctx.lineCap = 'round';
    for (var i = 0; i < arr.length; i++) {
      var p = arr[i];
      var life = p.age / p.life;
      if (life <= 0 || life >= 1) continue;
      var fade = Math.pow(1 - life, 1.16);
      var fadeIn = p.fadeIn > 0 ? clamp(p.age / p.fadeIn, 0, 1) : 1;
      var tw = 1;
      if (p.tw > 0) tw = 1 - p.tw + p.tw * (0.5 + 0.5 * Math.sin(p.age * p.twSpeed + p.twPhase));
      var alpha = fade * fadeIn * tw;
      if (alpha < 0.012) continue;
      if (p.tail > 0) {
        var fromX, fromY;
        var trailLife = 1;
        if (p.radial) {
          // Radial shells follow a damped path.  Reconstruct the earlier point on
          // that path so each spark keeps a real luminous wake instead of a ring.
          var trailSpan = p.tail * 24;
          // Old blossoms let go of their long geometric spokes and become a
          // cloud of drifting sparks, as real charcoal trails break up in wind.
          trailLife = clamp(1 - (life - 0.38) / 0.42, 0, 1);
          if (trailLife <= 0.012) {
            trailLife = 0;
          } else {
            trailSpan *= 0.10 + 0.90 * trailLife;
          }
          var nNow = p.age * 60, nPrev = Math.max(0, (p.age - trailSpan) * 60);
          var hist = (Math.pow(p.drag, nPrev) - Math.pow(p.drag, nNow)) / (60 * (1 - p.drag));
          fromX = p.x - p.v0x * hist;
          fromY = p.y - p.v0y * hist;
        } else {
          var back = p.tail * (0.52 + 0.48 * (1 - life));
          fromX = p.x - p.vx * back;
          fromY = p.y - p.vy * back;
        }
        if (p.radial && trailLife > 0) {
          // A soft coloured sheath and a hotter, finer core give every spark a
          // real bloom without expensive per-particle shadow blurs.
          if (!lightMode) {
            ctx.globalAlpha = Math.min(0.34, alpha * 0.135 * (0.55 + 0.45 * trailLife));
            ctx.strokeStyle = p.css;
            ctx.lineWidth = p.size * (1 - life * 0.26) * 2.28;
            ctx.beginPath(); ctx.moveTo(fromX, fromY); ctx.lineTo(p.x, p.y); ctx.stroke();
          }
          ctx.globalAlpha = Math.min(0.92, alpha * 0.83 * (0.68 + 0.32 * trailLife));
          ctx.strokeStyle = p.cssBright;
          ctx.lineWidth = p.size * (1 - life * 0.34) * (lightMode ? 1.12 : 0.88);
          ctx.beginPath(); ctx.moveTo(fromX, fromY); ctx.lineTo(p.x, p.y); ctx.stroke();
        } else if (!p.radial) {
          ctx.globalAlpha = Math.min(0.9, alpha * 0.68);
          ctx.strokeStyle = p.cssBright;
          ctx.lineWidth = p.size * (1 - life * 0.36);
          ctx.beginPath(); ctx.moveTo(fromX, fromY); ctx.lineTo(p.x, p.y); ctx.stroke();
        }
      }
      var s = p.glow * (1 - life * 0.32) * (0.90 + 0.10 * tw);
      ctx.globalAlpha = Math.min(1, alpha * (p.soft ? 0.85 : 0.98));
      ctx.drawImage(p.sprite, p.x - s, p.y - s, s * 2, s * 2);
    }
  }

  function drawRockets() {
    var arr = engine.rockets;
    for (var i = 0; i < arr.length; i++) {
      var r = arr[i];
      var s = U * 0.012;
      ctx.globalAlpha = 0.96;
      ctx.drawImage(r.sprite, r.x - s, r.y - s, s * 2, s * 2);
      ctx.globalAlpha = 0.37;
      var big = s * 2.45;
      ctx.drawImage(r.sprite, r.x - big, r.y - big, big * 2, big * 2);
    }
  }

  function drawTexts(time) {
    var texts = engine.texts;
    for (var ti = 0; ti < texts.length; ti++) {
      var txt = texts[ti];
      var t = time - txt.start;
      if (t < 0 || t > txt.total) continue;
      var inRaw = clamp(t / txt.inDur, 0, 1);
      var releasing = t > txt.inDur + txt.hold;
      var q = releasing ? clamp((t - txt.inDur - txt.hold) / txt.outDur, 0, 1) : 0;
      var list = txt.particles;
      for (var i = 0; i < list.length; i++) {
        var p = list[i];
        var localT = Math.max(0, t - p.delay);
        var u = txt.mode === 'burst' ? easeOutCubic(clamp(localT / txt.inDur, 0, 1)) : easeOutQuint(clamp(localT / txt.inDur, 0, 1));
        var x, y;
        if (releasing) {
          x = p.tx + p.rvx * q;
          y = p.ty + p.rvy * q + U * 0.022 * q * q * (txt.mode === 'burst' ? 1 : 0.6);
        } else {
          x = lerp(p.sx, p.tx, u);
          y = lerp(p.sy, p.ty, u) + Math.sin(Math.PI * u) * p.orbit;
          // Tiny breathing shimmer while the letters hold.
          var held = inRaw >= 0.99 ? Math.max(0, t - txt.inDur) : 0;
          if (held > 0) {
            x += Math.sin(p.phase + held * 5.1) * U * 0.0013;
            y += Math.cos(p.phase * 1.7 + held * 4.7) * U * 0.0018;
          }
        }
        var twinkle = 0.72 + 0.28 * Math.sin(p.phase + t * p.speed);
        var alpha;
        if (releasing) alpha = Math.pow(1 - q, 1.55) * (0.62 + 0.38 * twinkle);
        else alpha = Math.pow(clamp(localT / (txt.inDur * 0.72), 0, 1), 0.75) * (0.68 + 0.32 * twinkle);
        if (alpha < 0.012) continue;
        var size = p.size * (releasing ? 1 - q * 0.34 : 0.84 + 0.19 * twinkle);
        ctx.globalAlpha = Math.min(1, alpha);
        ctx.drawImage(p.sprite, x - size, y - size, size * 2, size * 2);
      }
    }
  }

  function render(time) {
    // Opaque cached landscape, in physical pixels.
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.globalCompositeOperation = 'source-over';
    ctx.globalAlpha = 1;
    var activeBg = rasterAssetsReady ? (state === 'invite' ? bgInviteCanvas : bgShowCanvas) : bgCanvas;
    ctx.drawImage(activeBg, 0, 0);
    ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
    if (!rasterAssetsReady) {
      drawStars(time);
      drawShore(time);
    }
    if (!rasterAssetsReady) {
      drawAmbientGlows(time);
      drawReflections(time);
    }
    ctx.globalCompositeOperation = 'lighter';
    drawRibbon(time);
    drawParticles();
    drawRockets();
    drawTexts(time);
    ctx.globalCompositeOperation = 'source-over';
    ctx.globalAlpha = 1;
  }

  // ---------------------------------------------------------------------------
  // Playback, audio and page states
  // ---------------------------------------------------------------------------
  function setState(next) {
    state = next;
    app.dataset.state = next;
    var finalEl = document.getElementById('finale');
    finalEl.setAttribute('aria-hidden', next === 'finale' ? 'false' : 'true');
  }

  function clockTime() {
    if (manualTime != null) return manualTime;
    if (state === 'invite') return 0;
    // Performance time drives the 39-second show; the 30-second official
    // preview repeats its hook section independently and never shortens the show.
    return (performance.now() - startPerf) / 1000;
  }

  function setAudioPhase(showTime) {
    var dur = isFinite(audio.duration) && audio.duration > 1 ? audio.duration : 30;
    var start = Math.min(AUDIO_PREVIEW_START, Math.max(0, dur - 2));
    if (start <= 0) {
      audio.currentTime = audio.loop ? (Math.max(0, showTime) % dur) : Math.min(Math.max(0, showTime), Math.max(0, dur - 0.05));
      return;
    }
    var cycle = Math.max(1, dur - start);
    audio.currentTime = start + (Math.max(0, showTime) % cycle);
  }

  function startShow(offset) {
    offset = offset || 0;
    if (resizeTimer) { clearTimeout(resizeTimer); resizeTimer = 0; }
    manualTime = null;
    finalShown = false;
    resetEngine();
    setState('show');
    startPerf = performance.now() - offset * 1000;
    lastFramePerf = performance.now();
    lastShowTime = offset;
    if (offset > 0.02) simulateTo(offset);
    try {
      audio.muted = false;
      muteButton.classList.remove('is-muted');
      muteButton.setAttribute('aria-pressed', 'false');
      muteButton.setAttribute('aria-label', '静音');
      setAudioPhase(offset);
      var pr = audio.play();
      if (pr && pr.catch) pr.catch(function () { /* visuals still play if a browser blocks audio */ });
    } catch (err) { /* visual show is independent of audio support */ }
    srStatus.textContent = '跨年烟花秀开始了。';
    if (!rafId) rafId = requestAnimationFrame(frame);
  }

  function replayShow() {
    manualTime = null;
    try { audio.pause(); setAudioPhase(0); } catch (err) {}
    resetEngine();
    finalShown = false;
    setState('show');
    startPerf = performance.now();
    lastFramePerf = performance.now();
    lastShowTime = 0;
    try {
      audio.muted = false;
      muteButton.classList.remove('is-muted');
      muteButton.setAttribute('aria-pressed', 'false');
      muteButton.setAttribute('aria-label', '静音');
      var pr = audio.play();
      if (pr && pr.catch) pr.catch(function () {});
    } catch (err) {}
    srStatus.textContent = '烟花秀重新开始。';
  }

  function showFinale() {
    if (finalShown) return;
    finalShown = true;
    setState('finale');
    if (blessingLine && !blessingTimer) {
      blessingIndex = 0;
      blessingLine.textContent = QIAOYU_BLESSINGS[0];
      blessingLine.classList.remove('is-swapping');
      blessingTimer = setInterval(function () {
        if (state !== 'finale') return;
        blessingLine.classList.add('is-swapping');
        setTimeout(function () {
          blessingIndex = (blessingIndex + 1) % QIAOYU_BLESSINGS.length;
          blessingLine.textContent = QIAOYU_BLESSINGS[blessingIndex];
          blessingLine.classList.remove('is-swapping');
        }, 360);
      }, 3600);
    }
    srStatus.textContent = '新年快乐。愿新的一年，所愿皆成真。';
  }

  function frame(now) {
    rafId = requestAnimationFrame(frame);
    if (state === 'invite') {
      render(performance.now() / 1000);
      return;
    }
    var time = clockTime();
    var dt = Math.min(0.045, Math.max(0, (now - lastFramePerf) / 1000));
    lastFramePerf = now;
    if (manualTime != null) {
      render(manualTime);
      return;
    }
    if (time < lastShowTime - 0.25) {
      // The audio was rewound by a media control; begin a clean visual pass from that point.
      simulateTo(Math.max(0, time));
      lastShowTime = Math.max(0, time);
    }
    advance(dt, time);
    lastShowTime = time;
    if (state === 'show') render(time);
    else if (state === 'finale') render(time);
    if (time >= FINALE_AT && state === 'show') showFinale();
    if (time >= SHOW_DURATION + 0.8) {
      if (state === 'finale') render(SHOW_DURATION);
      cancelAnimationFrame(rafId); rafId = 0;
    }
  }

  function toggleMute() {
    audio.muted = !audio.muted;
    muteButton.classList.toggle('is-muted', audio.muted);
    muteButton.setAttribute('aria-pressed', audio.muted ? 'true' : 'false');
    muteButton.setAttribute('aria-label', audio.muted ? '打开音乐' : '静音');
  }

  startButton.addEventListener('click', function () { startShow(0); });
  replayButton.addEventListener('click', replayShow);
  muteButton.addEventListener('click', toggleMute);
  audio.addEventListener('ended', function () {
    // The full official 30-second preview plays once from the beginning.
  });
  audio.addEventListener('error', function () {
    // Keep a fallback clock and controls usable if the network drops the MP3.
    muteButton.classList.add('is-muted');
  });
  document.addEventListener('visibilitychange', function () {
    if (state !== 'show' && state !== 'finale') return;
    if (document.hidden) {
      if (audio && !audio.paused) {
        try { audio.pause(); } catch (err) {}
        manualTime = clockTime();
      }
    } else if (manualTime != null) {
      var resumeAt = manualTime;
      manualTime = null;
      startPerf = performance.now() - resumeAt * 1000;
      lastFramePerf = performance.now();
      try {
        setAudioPhase(resumeAt);
        var pr = audio.play();
        if (pr && pr.catch) pr.catch(function () {});
      } catch (err) {}
    }
  });
  window.addEventListener('pagehide', function () {
    if (state === 'show' && audio && !audio.paused) { try { audio.pause(); } catch (err) {} }
  });

  // Resize uses a short debounce. Rotating mid-show re-lays the landscape and rebuilds deterministically.
  window.addEventListener('resize', function () {
    if (resizeTimer) clearTimeout(resizeTimer);
    resizeTimer = setTimeout(function () {
      resizeTimer = 0;
      var wasRunning = state === 'show' || state === 'finale';
      var at = wasRunning && manualTime == null ? clockTime() : 0;
      layoutScene();
      buildTimeline();
      if (wasRunning) {
        if (audio && !audio.paused) { try { audio.pause(); } catch (err) {} }
        simulateTo(clamp(at, 0, SHOW_DURATION));
        startPerf = performance.now() - at * 1000;
        lastFramePerf = performance.now();
        lastShowTime = at;
        try { setAudioPhase(at); var p = audio.play(); if (p && p.catch) p.catch(function () {}); } catch (err) {}
      } else {
        render(performance.now() / 1000);
      }
    }, 180);
  });

  function layoutScene() {
    W = Math.max(280, window.innerWidth || document.documentElement.clientWidth || 1);
    H = Math.max(360, window.innerHeight || document.documentElement.clientHeight || 1);
    portrait = H >= W * 1.08;
    coarse = !!(window.matchMedia && window.matchMedia('(pointer: coarse)').matches);
    lightMode = coarse || W < 760;
    var fit = Math.sqrt(3600000 / (W * H));
    DPR = Math.max(1, Math.min(window.devicePixelRatio || 1, coarse ? 1.0 : 1.65, fit));
    canvas.width = Math.round(W * DPR);
    canvas.height = Math.round(H * DPR);
    canvas.style.width = W + 'px';
    canvas.style.height = H + 'px';
    horizon = H * (portrait ? 0.75 : 0.72);
    lakeH = H - horizon;
    U = Math.min(W, H * (portrait ? 0.63 : 0.95));
    Q = coarse ? 0.34 : (portrait ? 0.72 : 0.96);
    if (W < 360) Q *= 0.88;
    buildBackground();
    if (rasterAssetsReady) buildRasterBackgrounds();
  }

  // Time-synced midnight: 23:59:55 in Beijing.  Opening during the five-second
  // window joins the show at the matching bar; outside it the button starts on demand.
  function beijingNow() {
    var now = new Date();
    return new Date(now.getTime() + (BEIJING_OFFSET + now.getTimezoneOffset()) * 60000);
  }
  function syncOffset() {
    var b = beijingNow();
    if (b.getFullYear() === YEAR - 1 && b.getMonth() === 11 && b.getDate() === 31) {
      var sec = b.getHours() * 3600 + b.getMinutes() * 60 + b.getSeconds() + b.getMilliseconds() / 1000;
      var delta = sec - (23 * 3600 + 59 * 60 + 55);
      if (delta >= 0 && delta <= SHOW_DURATION) return delta;
    }
    if (b.getFullYear() === YEAR && b.getMonth() === 0 && b.getDate() === 1) {
      var sec2 = b.getHours() * 3600 + b.getMinutes() * 60 + b.getSeconds() + b.getMilliseconds() / 1000;
      if (sec2 <= SHOW_DURATION) return sec2;
      if (sec2 > 12 * 3600) {
        // Just after local midnight in a timezone ahead of Beijing is still Dec 31 in Beijing.
        return null;
      }
    }
    return null;
  }

  // A small debugging/QA surface: does not interfere with normal playback.
  window.__fireworkShow = {
    seek: function (seconds) {
      seconds = clamp(Number(seconds) || 0, 0, SHOW_DURATION);
      manualTime = seconds;
      if (state === 'invite') setState('show');
      try { audio.pause(); audio.currentTime = seconds; } catch (err) {}
      simulateTo(seconds);
      render(seconds);
      if (seconds >= FINALE_AT) showFinale(); else { finalShown = false; setState('show'); }
      return { time: seconds, particles: engine.particles.length, rockets: engine.rockets.length };
    },
    resume: function () {
      var at = manualTime == null ? 0 : manualTime;
      manualTime = null;
      startPerf = performance.now() - at * 1000;
      lastFramePerf = performance.now();
      lastShowTime = at;
      if (state === 'invite') setState('show');
      // QA clock: let the performance-time fallback drive the visuals without
      // depending on an audio seek completing in a headless browser.
      try { audio.pause(); audio.currentTime = at; } catch (err) {}
      if (!rafId) rafId = requestAnimationFrame(frame);
    },
    getState: function () { return { state: state, time: manualTime == null ? clockTime() : manualTime, particles: engine.particles.length }; },
    duration: SHOW_DURATION,
    finaleAt: FINALE_AT
  };

  layoutScene();
  buildTimeline();
  render(0);
  function onRasterAssetLoad() {
    rasterLoaded++;
    if (rasterLoaded >= 2) {
      rasterAssetsReady = true;
      buildRasterBackgrounds();
      render(state === 'invite' ? 0 : clockTime());
    }
  }
  rasterCastle.onload = onRasterAssetLoad;
  rasterBackdrop.onload = onRasterAssetLoad;
  rasterBackdrop.src = 'assets/castle-winter-backdrop.jpg';
  rasterCastle.src = 'assets/castle-winter.jpg';
  rafId = requestAnimationFrame(frame);
})();
