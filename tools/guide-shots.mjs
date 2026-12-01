// Takes the IDE guide's screenshots: serves web/ on a local port, opens the
// IDE in headless Chrome through links that set its state (see "links" in
// web/ide.js), and saves each page as web/site/guide/img/<name>.png.
//
//   node tools/build-web.mjs && node tools/guide-shots.mjs [--chrome path] [--only name]
//
// Run it again whenever the IDE changes how it looks.
import { spawn } from 'node:child_process';
import { createServer } from 'node:http';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, extname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const web = join(root, 'web');
const outDir = join(web, 'site', 'guide', 'img');
const args = Object.fromEntries(process.argv.slice(2).reduce((acc, a, i, all) => (a.startsWith('--') ? [...acc, [a.slice(2), all[i + 1]]] : acc), []));

// name, the IDE link, the window size
const SHOTS = [
  ['ide', 'example=minpath&view=model&tab=minpath', [1280, 760]],
  ['why', 'example=minpath&why=minpath:7', [1280, 760]],
  ['debug', 'example=minpath&debug=3', [1280, 760]],
  ['graph', 'example=ancestors&graph=pdg&node=ancestor', [1280, 760]],
  ['picture', 'example=towers-of-hanoi&view=picture&frame=7', [1280, 760]],
  ['search', 'example=map-colouring&view=picture&show=film&frame=40', [1280, 760]],
  ['data', 'example=bill-of-materials&left=data&tab=total', [1280, 760]],
];

const TYPES = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml', '.png': 'image/png', '.ico': 'image/x-icon' };

function chromePath() {
  if (args.chrome) return args.chrome;
  const candidates = process.platform === 'win32'
    ? [join(process.env.ProgramFiles ?? '', 'Google/Chrome/Application/chrome.exe'), join(process.env['ProgramFiles(x86)'] ?? '', 'Google/Chrome/Application/chrome.exe'),
      join(process.env.LOCALAPPDATA ?? '', 'Google/Chrome/Application/chrome.exe'), join(process.env['ProgramFiles(x86)'] ?? '', 'Microsoft/Edge/Application/msedge.exe')]
    : process.platform === 'darwin'
      ? ['/Applications/Google Chrome.app/Contents/MacOS/Google Chrome']
      : ['/usr/bin/google-chrome', '/usr/bin/chromium', '/usr/bin/chromium-browser'];
  const found = candidates.find((p) => p && existsSync(p));
  if (!found) throw new Error('no Chrome found: pass --chrome <path>');
  return found;
}

const server = createServer((req, res) => {
  const path = normalize(decodeURIComponent(new URL(req.url, 'http://x').pathname)).replace(/^([/\\])+/, '');
  const file = join(web, path || 'index.html');
  if (!file.startsWith(web) || !existsSync(file) || statSync(file).isDirectory()) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { 'content-type': TYPES[extname(file)] ?? 'application/octet-stream' });
  res.end(readFileSync(file));
});
await new Promise((ok) => server.listen(0, '127.0.0.1', ok));
const port = server.address().port;
const chrome = chromePath();
const profile = mkdtempSync(join(tmpdir(), 'dlq-shots-'));
mkdirSync(outDir, { recursive: true });

function run(cmd, argv) {
  return new Promise((done) => {
    const p = spawn(cmd, argv, { stdio: ['ignore', 'ignore', 'pipe'] });
    let stderr = '';
    p.stderr.on('data', (d) => { stderr += d; });
    const timer = setTimeout(() => p.kill(), 90000);
    p.on('exit', () => { clearTimeout(timer); done({ stderr }); });
  });
}

let failed = 0;
for (const [name, query, [w, h]] of SHOTS) {
  if (args.only && args.only !== name) continue;
  const file = join(outDir, `${name}.png`);
  rmSync(file, { force: true });
  // a page of its own each time, so that nothing it stores leaks into the next
  // asynchronously: the server above must answer Chrome meanwhile
  const r = await run(chrome, ['--headless=new', '--disable-gpu', '--hide-scrollbars', '--force-color-profile=srgb', '--lang=en-US',
    `--user-data-dir=${profile}`, `--window-size=${w},${h}`, '--virtual-time-budget=15000', `--screenshot=${file}`,
    `http://127.0.0.1:${port}/index.html?${query}`]);
  const ok = existsSync(file);
  if (!ok) failed++;
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${name}.png  ${query}${ok ? '' : `\n${r.stderr}`}`);
}
server.close();
rmSync(profile, { recursive: true, force: true });
process.exit(failed ? 1 : 0);
