// A PNG squeezer: each screenshot re-written losslessly in as few bytes as
// possible. Original code, standard library only: own PNG reader (chunk/CRC
// checks, inflate, unfilter, expansion to RGBA), own analysis (colour count,
// grey/opaque tests, single-transparent-value key), own palette and
// colour-type reduction, own per-row filter choice (fixed filters, the
// minimum-sum heuristic, and per-row deflate-size trials with dictionary
// context), screened by zlib level 6, the winner written by zlib level 9.
// Deterministic: fixed attempt counts, no clock, no environment reads.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

// ---------------------------------------------------------------- CRC-32

const CRC_TABLE = (() => {
  const table = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    table[n] = c;
  }
  return table;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// ---------------------------------------------------------------- chunk writing

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  new DataView(d.buffer).setUint32(0, width);
  new DataView(d.buffer).setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------------------------------------------------------------- decoding

const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
const READABLE = new Set(['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND']);

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

/** Decode a PNG to RGBA (4 bytes a pixel, rows top to bottom), or throw. */
function decodePng(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.length < SIGNATURE.length) throw new Error('not a PNG');
  for (let i = 0; i < SIGNATURE.length; i++) if (bytes[i] !== SIGNATURE[i]) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = SIGNATURE.length;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let idatDone = false;
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('cut-off chunk');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (!READABLE.has(type)) throw new Error(`unreadable chunk ${type}`);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`${type} CRC mismatch`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (header === null && type !== 'IHDR') throw new Error('first chunk is not IHDR');
    if (type !== 'IDAT' && idat.length > 0) idatDone = true;
    if (type === 'IHDR') {
      if (header !== null || len !== 13) throw new Error('bad IHDR');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], compression: data[10], filter: data[11], interlace: data[12] };
      if (header.width === 0 || header.height === 0 || header.depth !== 8) throw new Error('bad IHDR fields');
      if (!Object.hasOwn(CHANNELS, header.colourType)) throw new Error('bad colour type');
      if (header.compression !== 0 || header.filter !== 0 || header.interlace !== 0) throw new Error('bad IHDR methods');
    } else if (type === 'PLTE') {
      if (palette !== null || header.colourType !== 3 || idat.length > 0) throw new Error('bad PLTE');
      if (len === 0 || len % 3 !== 0 || len > 768) throw new Error('bad PLTE size');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null || idat.length > 0) throw new Error('bad tRNS');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null || len > palette.length / 3) throw new Error('bad tRNS for palette');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) throw new Error('bad tRNS size');
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) throw new Error('tRNS sample over 255');
      } else throw new Error('tRNS with colour type ' + ct);
      trns = data;
    } else if (type === 'IDAT') {
      if (idatDone) throw new Error('IDAT chunks not in a row');
      if (header.colourType === 3 && palette === null) throw new Error('IDAT before PLTE');
      idat.push(data);
    } else {
      if (len !== 0) throw new Error('non-empty IEND');
      ended = true;
    }
  }
  if (!ended || idat.length === 0) throw new Error('no IEND or no IDAT');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  } catch (err) {
    throw new Error('IDAT does not inflate: ' + err.message);
  }
  if (raw.length !== expected) throw new Error(`IDAT inflates to ${raw.length}, not ${expected}`);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error(`row ${y} filter ${ft}`);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- filtering

function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// ---------------------------------------------------------------- analysis

/** One pass: opaque/grey flags and the distinct colours (at most 256 kept). */
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const words = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  let many = false;
  const index = new Map();
  const entries = [];
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const w = words[i];
      const at = index.get(w);
      if (at === undefined) {
        if (index.size === 256) many = true;
        else {
          index.set(w, entries.length);
          entries.push({ word: w, r, g, b, a, count: 1, first: entries.length });
        }
      } else entries[at].count++;
    }
  }
  return { opaque, grey, many, entries: many ? null : entries };
}

/** The one fully transparent value keyable by tRNS, or null. */
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

/** Palette form: entries ordered (transparent first), PLTE/tRNS/indices. */
function paletteForm(rgba, entries, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const sorted = [...entries].sort((x, y) => {
    const tx = x.a === 255 ? 1 : 0;
    const ty = y.a === 255 ? 1 : 0;
    if (tx !== ty) return tx - ty;
    if (tx === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'first') return x.first - y.first;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(sorted.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(sorted.length * 3);
  let transparent = 0;
  sorted.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(sorted.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const words = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(words[i]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function channelForm(rgba, opaque, grey) {
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  return { colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns };
}

// ---------------------------------------------------------------- filter candidates

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

/**
 * Candidate filtered datas for one form. `choices` lists fixed filter types
 * and/or 'minsum' / 'brute'. Returns a Map in choice order: name -> raw data.
 */
function candidates(samples, width, height, bpp, choices) {
  const stride = width * bpp;
  const size = height * (stride + 1);
  const wantFixed = new Set(choices.filter((c) => typeof c === 'number'));
  const wantMinsum = choices.includes('minsum');
  const wantBrute = choices.includes('brute');
  const raws = new Map();
  for (const t of wantFixed) raws.set(t, new Uint8Array(size));
  if (wantMinsum) raws.set('minsum', new Uint8Array(size));
  if (wantBrute) raws.set('brute', new Uint8Array(size));
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const costs = new Float64Array(5);
  const trial = new Uint8Array(stride + 1);
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let bestType = 0;
    let bestCost = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trials[t]);
      const s = signedSum(trials[t]);
      costs[t] = s;
      if (s < bestCost) {
        bestCost = s;
        bestType = t;
      }
    }
    for (const t of wantFixed) {
      const raw = raws.get(t);
      raw[at] = t;
      raw.set(trials[t], at + 1);
    }
    if (wantMinsum) {
      const raw = raws.get('minsum');
      raw[at] = bestType;
      raw.set(trials[bestType], at + 1);
    }
    if (wantBrute) {
      const raw = raws.get('brute');
      const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
      let bt = 0;
      let blen = Infinity;
      for (let t = 0; t < 5; t++) {
        trial[0] = t;
        trial.set(trials[t], 1);
        const opts = before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before };
        const len = deflateSync(trial, opts).length;
        if (len < blen) {
          blen = len;
          bt = t;
        }
      }
      raw[at] = bt;
      raw.set(trials[bt], at + 1);
    }
  }
  return raws;
}

// ---------------------------------------------------------------- screen + write

const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });

const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

/** The smallest PNG of one RGBA image: screen forms/filters, write level 9. */
function squeeze(rgba, width, height) {
  const { opaque, grey, many, entries } = analyse(rgba);
  const forms = [];
  if (!many) {
    forms.push({ form: paletteForm(rgba, entries, 'count'), choices: [0] });
    forms.push({ form: paletteForm(rgba, entries, 'luminance'), choices: [0, 'minsum', 'brute'] });
    forms.push({ form: paletteForm(rgba, entries, 'first'), choices: [0, 'minsum', 'brute'] });
    if (grey) forms.push({ form: channelForm(rgba, opaque, grey), choices: [0, 1, 2, 4, 'minsum', 'brute'] });
  } else {
    forms.push({ form: channelForm(rgba, opaque, grey), choices: [0, 1, 2, 4, 'minsum', 'brute'] });
  }
  // Screen every form/filter choice at level 6; keep the best two distinct
  // screened candidates (a level-6 winner is not always the level-9 winner).
  let best = null;
  let second = null;
  for (const { form, choices } of forms) {
    const cands = candidates(form.samples, width, height, form.bpp, choices);
    const overhead = chunkBytes(form);
    for (const [name, raw] of cands) {
      const z = deflateSync(raw, SCREEN);
      const bytes = z.length + overhead;
      const cand = { form, raw, bytes };
      if (best === null || bytes < best.bytes) {
        second = best;
        best = cand;
      } else if (second === null || bytes < second.bytes) {
        second = cand;
      }
    }
  }
  // Final: each kept candidate re-deflated at level 9 under fixed option
  // sets (memLevel 8 is the default and beat memLevel 9 on practice); the
  // smallest stream wins, the first on a tie.
  const finals = [best, second].filter((c) => c !== null);
  const attempts = [
    { level: 9, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY },
    { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
    { level: 9, memLevel: 8, strategy: constants.Z_FILTERED },
    { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
  ];
  let winner = null;
  for (const cand of finals) {
    for (const opts of attempts) {
      const z = deflateSync(cand.raw, opts);
      if (winner === null || z.length < winner.z.length) winner = { form: cand.form, z };
    }
  }
  const idat = new Uint8Array(winner.z.buffer, winner.z.byteOffset, winner.z.length);
  return pngOfForm(width, height, winner.form, idat);
}

// ---------------------------------------------------------------- driver

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeeze(image.rgba, image.width, image.height));
}
