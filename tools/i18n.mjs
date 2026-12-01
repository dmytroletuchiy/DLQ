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
//   site  the content of each element marked data-t, and the content
//         attribute of each meta marked data-t-content, in web/site/index.html
//         and web/site/guide/index.html
//   ide   the content of each element marked data-t in web/index.html, every
//         title, placeholder and aria-label there, and the first argument of
//         each t('...') in web/ide.js and web/picture.js
// tools/build-site.mjs writes the translated pages, tools/build-web.mjs the
// IDE's tables (web/i18n/<lang>.js).
import { existsSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

export const root = join(dirname(fileURLToPath(import.meta.url)), '..');
export const LANGS = ['en', 'uk', 'zh', 'es', 'pt', 'fr', 'de', 'ja', 'ko', 'it', 'pl', 'tr'];
export const HTML_LANG = { zh: 'zh-Hans', pt: 'pt-BR' };
export const NAMES = {
  en: 'English', uk: 'Українська', zh: '中文', es: 'Español', pt: 'Português', fr: 'Français',
  de: 'Deutsch', ja: '日本語', ko: '한국어', it: 'Italiano', pl: 'Polski', tr: 'Türkçe',
};
export const SITE_PAGES = ['index.html', 'guide/index.html']; // under web/site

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
  if (!existsSync(file)) return { site: {}, ide: {} };
  const j = JSON.parse(readFileSync(file, 'utf8'));
  const clean = (o) => Object.fromEntries(Object.entries(o ?? {}).map(([k, v]) => [norm(k), v]));
  return { site: clean(j.site), ide: clean(j.ide) };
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

function main() {
  const cmd = process.argv[2];
  if (cmd === 'extract') {
    const source = { site: siteTexts(), ide: ideTexts() };
    writeFileSync(join(root, 'i18n', 'source.json'), JSON.stringify(source, null, 1) + '\n');
    console.log(`i18n/source.json: ${source.site.length} site texts, ${source.ide.length} IDE texts`);
  } else if (cmd === 'check') {
    const source = { site: siteTexts(), ide: ideTexts() };
    let missing = 0;
    for (const lang of LANGS.slice(1)) {
      const t = readLang(lang);
      const lack = { site: source.site.filter((x) => !(x in t.site)), ide: source.ide.filter((x) => !(x in t.ide)) };
      const extra = { site: Object.keys(t.site).filter((x) => !source.site.includes(x)), ide: Object.keys(t.ide).filter((x) => !source.ide.includes(x)) };
      missing += lack.site.length + lack.ide.length;
      console.log(`${lang}: lacks ${lack.site.length} site and ${lack.ide.length} IDE texts; ${extra.site.length + extra.ide.length} no longer used`);
      if (process.argv.includes('--list')) for (const x of [...lack.site, ...lack.ide]) console.log(`   ${x.slice(0, 110)}`);
    }
    process.exitCode = process.argv.includes('--strict') && missing ? 1 : 0;
  } else if (cmd === 'merge') {
    // i18n/<lang>.list.json: { site: [...], ide: [...] }, the translations of
    // i18n/source.json in its order; checked, then keyed into i18n/<lang>.json
    const lang = process.argv[3];
    const source = JSON.parse(readFileSync(join(root, 'i18n', 'source.json'), 'utf8'));
    const list = JSON.parse(readFileSync(join(root, 'i18n', `${lang}.list.json`), 'utf8'));
    const old = readLang(lang);
    const result = { site: { ...old.site }, ide: { ...old.ide } };
    let problems = 0;
    for (const part of ['site', 'ide']) {
      const src = source[part];
      const tr = list[part] ?? [];
      if (tr.length !== src.length) { console.log(`${lang} ${part}: ${tr.length} translations for ${src.length} texts`); problems++; continue; }
      src.forEach((en, i) => {
        const why = mismatch(en, String(tr[i] ?? ''));
        if (why) { console.log(`${lang} ${part} #${i}: ${why}\n   en: ${en.slice(0, 100)}\n   ${lang}: ${String(tr[i]).slice(0, 100)}`); problems++; return; }
        result[part][en] = norm(tr[i]);
      });
    }
    writeFileSync(join(root, 'i18n', `${lang}.json`), JSON.stringify(result, null, 1) + '\n');
    console.log(`i18n/${lang}.json: ${Object.keys(result.site).length} site and ${Object.keys(result.ide).length} IDE texts; ${problems} problem(s)`);
    process.exitCode = problems ? 1 : 0;
  } else {
    console.log('usage: node tools/i18n.mjs extract | check [--list] [--strict] | merge <lang>');
  }
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) main();
