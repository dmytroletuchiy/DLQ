// Builds the website into a folder (default target/site):
//   /      web/site/   the home page
//   /ide/  web/        the IDE, with the engine built to WebAssembly
// GitHub Actions deploys the folder to GitHub Pages (https://dlq-lang.org).
// usage: node tools/build-site.mjs [output folder]
import { execFileSync } from 'node:child_process';
import { cpSync, mkdirSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const out = resolve(process.argv[2] || join(root, 'target', 'site'));

execFileSync(process.execPath, [join(root, 'tools', 'build-web.mjs')], { stdio: 'inherit' });

rmSync(out, { recursive: true, force: true });
mkdirSync(join(out, 'ide'), { recursive: true });
cpSync(join(root, 'web', 'site'), out, { recursive: true });
for (const f of ['index.html', 'ide.css', 'ide.js', 'dlq-wasm.js', 'examples.js']) {
  cpSync(join(root, 'web', f), join(out, 'ide', f));
}
// The icons (tools/make-icons.py) serve both the home page and the IDE.
for (const f of ['favicon.svg', 'favicon.ico', 'apple-touch-icon.png']) {
  cpSync(join(root, 'web', f), join(out, f));
  cpSync(join(root, 'web', f), join(out, 'ide', f));
}
writeFileSync(join(out, 'CNAME'), 'dlq-lang.org\n');
console.log(`site built in ${out}`);
