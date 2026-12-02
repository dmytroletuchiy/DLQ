// The languages of the site and the IDE.
//
// English is the source. Each other language is i18n/<lang>.json:
//   { "site": { "<English>": "<translation>", ... }, "ide": { ... } }
// keyed by the English text with its whitespace runs made one space, so that
// a changed English text simply has no translation until it gets one - the
// page shows the English meanwhile, and `check` lists it.
//
//   node tools/i18n.mjs extract   writes i18n/source.json: every English text
//   node tools/i18n.mjs check     what each language lacks, and what it has
//                                 that the source no longer does
//
// What is a text:
//   examples  the comments of the programs in examples/ (see commentPieces)
//   site  the content of each element marked data-t, and the content
//         attribute of each meta marked data-t-content, in web/site/index.html
//         and the other pages of SITE_PAGES
//   ide   the content of each element marked data-t in web/index.html, every
//         title, placeholder and aria-label there, and the first argument of
//         each t('...') in web/ide.js and web/picture.js
// tools/build-site.mjs writes the translated pages, tools/build-web.mjs the
// IDE's tables (web/i18n/<lang>.js).
import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

export const root = join(dirname(fileURLToPath(import.meta.url)), '..');
export const LANGS = ['en', 'uk', 'zh', 'es', 'pt', 'fr', 'de', 'ja', 'ko', 'it', 'pl', 'tr'];
export const HTML_LANG = { zh: 'zh-Hans', pt: 'pt-BR' };
export const NAMES = {
  en: 'English', uk: 'Українська', zh: '中文', es: 'Español', pt: 'Português', fr: 'Français',
  de: 'Deutsch', ja: '日本語', ko: '한국어', it: 'Italiano', pl: 'Polski', tr: 'Türkçe',
};
/** A language's short mark for a button: a code a reader knows (UA, not uk, for Ukrainian). */
export const SHORT = { en: 'EN', uk: 'UA', zh: 'ZH', es: 'ES', pt: 'PT', fr: 'FR', de: 'DE', ja: 'JA', ko: 'KO', it: 'IT', pl: 'PL', tr: 'TR' };
export const SITE_PAGES = ['index.html', 'guide/index.html', 'history/index.html']; // under web/site

export const norm = (s) => String(s).replace(/\s+/g, ' ').trim();

/** The elements marked data-t in an HTML text: [{ start, end, open, inner }], inner from start to end. */
export function marked(html) {
  const out = [];
  const re = /<([a-zA-Z][\w-]*)\b[^>]*\sdata-t(?=[\s>])[^>]*>/g;
  let m;
  while ((m = re.exec(html))) {
    const tag = m[1].toLowerCase();
    const start = m.index + m[0].length;
    // the matching close: count the opens and closes of the same tag
    const tagRe = new RegExp(`<(/?)${tag}\\b[^>]*>`, 'gi');
    tagRe.lastIndex = start;
    let depth = 1;
    let t;
    while (depth && (t = tagRe.exec(html))) depth += t[1] ? -1 : 1;
    if (depth) throw new Error(`no </${tag}> for ${m[0]}`);
    out.push({ start, end: t.index, open: m[0], inner: html.slice(start, t.index) });
  }
  return out;
}

const metaRe = /<meta\b[^>]*\sdata-t-content\b[^>]*>/g;
const contentOf = (tag) => /\scontent="([^"]*)"/.exec(tag)?.[1] ?? '';
const unescapeHtml = (s) => s.replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&');

/** The English texts of the site's pages. */
export function siteTexts() {
  const texts = [];
  for (const page of SITE_PAGES) {
    const html = readFileSync(join(root, 'web', 'site', page), 'utf8');
    for (const el of marked(html)) texts.push(norm(el.inner));
    for (const meta of html.match(metaRe) ?? []) texts.push(norm(contentOf(meta)));
  }
  return [...new Set(texts)].filter(Boolean);
}

/** The English texts of the IDE. */
export function ideTexts() {
  const texts = [];
  const html = readFileSync(join(root, 'web', 'index.html'), 'utf8');
  for (const el of marked(html)) texts.push(norm(el.inner));
  for (const m of html.matchAll(/\s(?:title|placeholder|aria-label)="([^"]*)"/g)) texts.push(norm(unescapeHtml(m[1])));
  for (const file of ['ide.js', 'picture.js']) {
    const js = readFileSync(join(root, 'web', file), 'utf8');
    for (const m of js.matchAll(/\bt\(\s*(['"])((?:\\.|(?!\1)[^\\])*)\1/g)) {
      texts.push(norm(m[2].replace(/\\(.)/g, (all, c) => (c === 'n' ? '\n' : c))));
    }
  }
  return [...new Set(texts)].filter((x) => x && /\p{L}/u.test(x));
}

export function readLang(lang) {
  const file = join(root, 'i18n', `${lang}.json`);
  if (!existsSync(file)) return { site: {}, ide: {}, examples: {} };
  const j = JSON.parse(readFileSync(file, 'utf8'));
  const clean = (o) => Object.fromEntries(Object.entries(o ?? {}).map(([k, v]) => [norm(k), v]));
  return { site: clean(j.site), ide: clean(j.ide), examples: clean(j.examples) };
}

/** A site page in another language: its marked texts translated, its html lang set. */
export function translatePage(html, lang, table) {
  let out = '';
  let at = 0;
  for (const el of marked(html)) {
    if (el.start < at) continue; // inside an element already translated
    const tr = table[norm(el.inner)];
    out += html.slice(at, el.start) + (tr ?? el.inner);
    at = el.end;
  }
  out += html.slice(at);
  out = out.replace(metaRe, (tag) => {
    const tr = table[norm(contentOf(tag))];
    return tr ? tag.replace(/\scontent="[^"]*"/, ` content="${tr.replace(/"/g, '&quot;')}"`) : tag;
  });
  return out.replace(/<html lang="en">/, `<html lang="${HTML_LANG[lang] ?? lang}">`);
}

/** The marks a translator needs no more: data-t and data-t-content. */
export const unmark = (html) => html.replace(/\sdata-t(?:-content)?(?=[\s>])/g, '');

/** Why a translation does not fit its English text: placeholders, tags or code that differ; null if it fits. */
export function mismatch(en, tr) {
  if (!norm(tr)) return 'empty';
  const bag = (s, re) => [...s.matchAll(re)].map((m) => m[0]).sort().join(' ');
  if (bag(en, /\{\w+\}/g) !== bag(tr, /\{\w+\}/g)) return 'placeholders differ';
  const tags = (s) => bag(s, /<\/?[a-z][a-z0-9]*\b[^>]*>/gi);
  if (tags(en) !== tags(tr)) return 'HTML tags differ';
  const code = (s) => bag(s, /<(code|kbd|var)>[\s\S]*?<\/\1>/gi);
  if (code(en) !== code(tr)) return 'code differs';
  return null;
}

// ---- the examples' comments ----
//
// A comment of an example is a text to translate; its code never is. The
// texts of a program:
//   - a paragraph of comment lines at the left margin (the header), up to a
//     line that is code in a comment (indented by three spaces or more);
//   - an indented comment line (a rule's reading, a heading), with the lines
//     after it that continue it (indented by two spaces after the //);
//   - a comment after code on its line.
// The `// mode:` and `// picture:` lines are read by the IDE: never texts.

const PRAGMA = /^\s*\/\/\s*(?:mode|picture):/;
const COMMENT = /^(\s*)\/\/ ?(.*)$/;

/** Where the comment after code on a line starts (outside quoted strings), or -1. */
function trailingAt(line) {
  let quote = null;
  for (let i = 0; i < line.length; i++) {
    const c = line[i];
    if (quote) { if (c === quote) quote = null; continue; }
    if (c === "'" || c === '"') quote = c;
    else if (c === '/' && line[i + 1] === '/') return i;
  }
  return -1;
}

/** The texts of a program: [{ from, to, indent, text, trail, code }]; lines from..to-1. */
export function commentPieces(source) {
  const lines = source.split('\n');
  const pieces = [];
  for (let i = 0; i < lines.length;) {
    const line = lines[i];
    const m = COMMENT.exec(line);
    if (m && !PRAGMA.test(line) && !/^ {3}/.test(m[2]) && m[2].trim()) {
      const indent = m[1];
      let j = i + 1;
      for (; j < lines.length; j++) {
        const n = COMMENT.exec(lines[j]);
        if (!n || n[1] !== indent || PRAGMA.test(lines[j]) || !n[2].trim()) break;
        if (indent === '' ? /^ {3}/.test(n[2]) : !/^ {2}\S/.test(n[2])) break;
      }
      const text = norm(lines.slice(i, j).map((l) => COMMENT.exec(l)[2]).join(' '));
      pieces.push({ from: i, to: j, indent, text, trail: false });
      i = j;
      continue;
    }
    if (!m) {
      const at = trailingAt(line);
      if (at > 0 && line.slice(0, at).trim()) {
        const text = norm(line.slice(at + 2));
        if (text) pieces.push({ from: i, to: i + 1, indent: '', text, trail: true, code: line.slice(0, at) });
      }
    }
    i++;
  }
  return pieces;
}

/** The width a character takes in the editor: two for the wide letters of East Asian scripts. */
const wide = (c) => /[ᄀ-ᅟ⺀-꓏가-힣豈-﫿︰-﹏＀-｠￠-￦]/.test(c);
const widthOf = (s) => [...s].reduce((w, c) => w + (wide(c) ? 2 : 1), 0);

/** A text broken into lines of at most `width` columns: at spaces, or between wide letters. */
function wrap(text, width) {
  const out = [];
  let line = '';
  for (const word of text.split(/(?<= )|(?=[⺀-鿿가-힣])|(?<=[⺀-鿿가-힣])/u)) {
    if (line && widthOf(line + word.trimEnd()) > width) { out.push(line.trimEnd()); line = word.trimStart(); } else line += word;
  }
  if (line.trim()) out.push(line.trimEnd());
  return out;
}

/** A program with its comments in another language; a text with no translation stays as it is. */
export function localizeExample(source, table) {
  const lines = source.split('\n');
  const pieces = commentPieces(source);
  for (const p of pieces.reverse()) {
    const tr = table[p.text];
    if (!tr) continue;
    if (p.trail) { lines[p.from] = `${p.code}// ${tr}`; continue; }
    const header = p.indent === '';
    const width = (header ? 78 : 100) - p.indent.length - 3;
    const body = wrap(tr, width).map((l, k) => `${p.indent}//${k && !header ? '   ' : ' '}${l}`);
    lines.splice(p.from, p.to - p.from, ...body);
  }
  return lines.join('\n');
}

/** The English texts of the examples. */
export function exampleTexts() {
  const dir = join(root, 'examples');
  const texts = [];
  for (const f of readdirSync(dir).filter((x) => x.endsWith('.dlq')).sort()) {
    for (const p of commentPieces(readFileSync(join(dir, f), 'utf8').replace(/\r\n/g, '\n'))) texts.push(p.text);
  }
  return [...new Set(texts)];
}

const PARTS = ['site', 'ide', 'examples'];
const sourceTexts = () => ({ site: siteTexts(), ide: ideTexts(), examples: exampleTexts() });

/** An example's comment that does not fit its English text: the names of the code it speaks of differ. */
export function exampleMismatch(en, tr) {
  if (!norm(tr)) return 'empty';
  // variables (X, LEN, L1, P2), and names written with an underscore or a digit;
  // English writes the article A too, so a lone A is not checked; and a capital
  // before an apostrophe may be a variable with a suffix (X'in) or an elided
  // article (L'albero, D'abord): the translation may have such ones over
  // (a name ends where Latin letters end: a particle may follow it at once, as in X는, Xが)
  const NAME = /(?<![A-Za-z0-9_À-ɏ])(?:[A-Z][A-Z0-9_]*|[a-z]+_[a-z_0-9]*|[a-z]+[0-9]+)(?![A-Za-z0-9_À-ɏ])/gu;
  const names = (s) => [...s.matchAll(NAME)].filter((m) => m[0] !== 'A')
    .map((m) => ({ name: m[0], elided: /^['’]/.test(s.slice(m.index + m[0].length)) }));
  const count = (list, f = () => true) => list.reduce((c, n) => (f(n) ? c.set(n.name, (c.get(n.name) ?? 0) + 1) : c), new Map());
  const need = count(names(en));
  const all = names(tr);
  const have = count(all);
  const elided = count(all, (n) => n.elided);
  const wrong = [];
  for (const name of new Set([...need.keys(), ...have.keys()])) {
    const e = need.get(name) ?? 0;
    const h = have.get(name) ?? 0;
    if (h < e || h - (elided.get(name) ?? 0) > e) wrong.push(`${name} ${e}/${h}`);
  }
  return wrong.length ? `names differ (English/translation): ${wrong.join(', ')}` : null;
}

function main() {
  const cmd = process.argv[2];
  if (cmd === 'extract') {
    const source = sourceTexts();
    writeFileSync(join(root, 'i18n', 'source.json'), JSON.stringify(source, null, 1) + '\n');
    console.log(`i18n/source.json: ${PARTS.map((p) => `${source[p].length} ${p}`).join(', ')} texts`);
  } else if (cmd === 'check') {
    const source = sourceTexts();
    let missing = 0;
    for (const lang of LANGS.slice(1)) {
      const t = readLang(lang);
      const lack = PARTS.flatMap((p) => source[p].filter((x) => !(x in t[p])));
      const extra = PARTS.flatMap((p) => Object.keys(t[p]).filter((x) => !source[p].includes(x)));
      missing += lack.length;
      console.log(`${lang}: lacks ${PARTS.map((p) => `${source[p].filter((x) => !(x in t[p])).length} ${p}`).join(', ')} texts; ${extra.length} no longer used`);
      if (process.argv.includes('--list')) for (const x of lack) console.log(`   ${x.slice(0, 110)}`);
    }
    process.exitCode = process.argv.includes('--strict') && missing ? 1 : 0;
  } else if (cmd === 'merge') {
    // i18n/<lang>.list.json: { site: [...], ide: [...], examples: [...] } (any of
    // them), the translations of i18n/source.json in its order; checked, then
    // keyed into i18n/<lang>.json beside what it has already
    const lang = process.argv[3];
    const source = JSON.parse(readFileSync(join(root, 'i18n', 'source.json'), 'utf8'));
    const list = JSON.parse(readFileSync(join(root, 'i18n', `${lang}.list.json`), 'utf8'));
    const result = readLang(lang);
    let problems = 0;
    for (const part of PARTS.filter((p) => p in list)) {
      const src = source[part];
      const tr = list[part];
      if (tr.length !== src.length) { console.log(`${lang} ${part}: ${tr.length} translations for ${src.length} texts`); problems++; continue; }
      src.forEach((en, i) => {
        const why = part === 'examples' ? exampleMismatch(en, String(tr[i] ?? '')) : mismatch(en, String(tr[i] ?? ''));
        if (why) { console.log(`${lang} ${part} #${i}: ${why}\n   en: ${en.slice(0, 100)}\n   ${lang}: ${String(tr[i]).slice(0, 100)}`); problems++; return; }
        result[part][en] = norm(tr[i]);
      });
    }
    writeFileSync(join(root, 'i18n', `${lang}.json`), JSON.stringify(result, null, 1) + '\n');
    console.log(`i18n/${lang}.json: ${PARTS.map((p) => `${Object.keys(result[p]).length} ${p}`).join(', ')} texts; ${problems} problem(s)`);
    process.exitCode = problems ? 1 : 0;
  } else {
    console.log('usage: node tools/i18n.mjs extract | check [--list] [--strict] | merge <lang>');
  }
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) main();
