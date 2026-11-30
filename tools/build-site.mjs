// Builds the website into a folder (default target/site):
//   /      web/site/   the home page
//   /ide/  web/        the IDE, with the engine built to WebAssembly
// GitHub Actions deploys the folder to GitHub Pages (https://dlq-lang.org).
// usage: node tools/build-site.mjs [output folder]
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const out = resolve(process.argv[2] || join(root, 'target', 'site'));

execFileSync(process.execPath, [join(root, 'tools', 'build-web.mjs')], { stdio: 'inherit' });

rmSync(out, { recursive: true, force: true });
mkdirSync(join(out, 'ide'), { recursive: true });
cpSync(join(root, 'web', 'site'), out, { recursive: true });
for (const f of ['index.html', 'ide.css', 'ide.js', 'picture.js', 'dlq-wasm.js', 'examples.js']) {
  cpSync(join(root, 'web', f), join(out, 'ide', f));
}
// The icons (tools/make-icons.py) serve both the home page and the IDE.
for (const f of ['favicon.svg', 'favicon.ico', 'apple-touch-icon.png']) {
  cpSync(join(root, 'web', f), join(out, f));
  cpSync(join(root, 'web', f), join(out, 'ide', f));
}
// GitHub Pages lets browsers keep a file for ten minutes: each script and
// stylesheet is linked with a fingerprint of its content, so that a page
// fetches the new version of a changed file at once.
for (const page of [join(out, 'index.html'), join(out, 'ide', 'index.html')]) {
  const dir = dirname(page);
  const html = readFileSync(page, 'utf8').replace(/(src|href)="([\w.-]+\.(?:js|css))"/g, (all, attr, file) => {
    const hash = createHash('sha256').update(readFileSync(join(dir, file))).digest('hex').slice(0, 10);
    return `${attr}="${file}?v=${hash}"`;
  });
  writeFileSync(page, html);
}
writeFileSync(join(out, 'CNAME'), 'dlq-lang.org\n');
console.log(`site built in ${out}`);
