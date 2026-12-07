// The languages of the site and the IDE. English is the source: each other
// language is a table from English texts to their translations
// (i18n/<lang>.json, made into web/i18n/<lang>.js by tools/build-web.mjs).
//
// A page loads this file first. It settles the page's language - the page's
// own (a translated page of the site), else lang= in the address's fragment
// (or, in an older link, its query), else the one chosen
// before, else the browser's - and, for a language other than English, loads
// its table before the scripts after it run. Then
//   DLQi18n.t('Step {k} of {n}', { k, n })   a text in the page's language
//   DLQi18n.apply(root)                       translates the elements marked data-t
//     (their content), and every title, placeholder and aria-label
(function () {
  'use strict';

  const LANGUAGES = [
    ['en', 'English'], ['uk', 'Українська'], ['zh', '中文'], ['es', 'Español'],
    ['pt', 'Português'], ['fr', 'Français'], ['de', 'Deutsch'], ['ja', '日本語'],
    ['ko', '한국어'], ['it', 'Italiano'], ['pl', 'Polski'], ['tr', 'Türkçe'],
  ];
  const KEY = 'dlq.lang';
  const codes = LANGUAGES.map(([c]) => c);
  const read = () => { try { return localStorage.getItem(KEY); } catch { return null; } };

  function settle() {
    const fixed = document.documentElement.dataset.lang;
    if (fixed) return fixed;
    const asked = new URLSearchParams(location.hash.slice(1)).get('lang') ?? new URLSearchParams(location.search).get('lang');
    if (asked && codes.includes(asked)) return asked;
    const kept = read();
    if (kept && codes.includes(kept)) return kept;
    for (const l of navigator.languages || [navigator.language || 'en']) {
      const c = String(l).toLowerCase().split('-')[0];
      if (codes.includes(c)) return c;
    }
    return 'en';
  }

  const lang = settle();
  const tables = {};
  const base = document.currentScript ? document.currentScript.src.replace(/i18n\.js(\?.*)?$/, '') : '';
  if (lang !== 'en') {
    // parsing waits for it: the scripts after this one find the table loaded
    document.write(`<script src="${base}i18n/${lang}.js"><\/script>`);
  }

  const norm = (s) => String(s).replace(/\s+/g, ' ').trim();

  function t(text, vars) {
    const table = tables[lang];
    const found = table && table[norm(text)];
    const s = found || text;
    return vars ? s.replace(/\{(\w+)\}/g, (all, k) => (k in vars ? String(vars[k]) : all)) : s;
  }

  function apply(root) {
    if (lang === 'en' || !tables[lang]) return;
    const table = tables[lang];
    (root || document).querySelectorAll('[data-t]').forEach((el) => {
      const tr = table[norm(el.innerHTML)];
      if (tr) el.innerHTML = tr;
    });
    // tooltips, placeholders and labels: on every element, so they need no mark
    for (const attr of ['title', 'placeholder', 'aria-label']) {
      (root || document).querySelectorAll(`[${attr}]`).forEach((el) => {
        const tr = table[norm(el.getAttribute(attr) || '')];
        if (tr) el.setAttribute(attr, tr);
      });
    }
  }

  /** Chooses a language for good: it is kept, and the page reloads in it. */
  function choose(code) {
    try { localStorage.setItem(KEY, code); } catch { /* storage unavailable */ }
    // in the fragment, beside the IDE's state (see web/ide.js), where it is read first
    const url = new URL(location.href);
    url.searchParams.delete('lang');
    const state = new URLSearchParams(url.hash.slice(1));
    state.set('lang', code);
    url.hash = state.toString();
    history.replaceState(null, '', url.toString());
    location.reload();
  }

  window.DLQi18n = { lang, languages: LANGUAGES, t, apply, choose, add: (code, table) => { tables[code] = table; } };
  document.documentElement.lang = lang === 'zh' ? 'zh-Hans' : lang === 'pt' ? 'pt-BR' : lang;
})();
