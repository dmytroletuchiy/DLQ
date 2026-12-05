// Tells the search engines that take IndexNow (Bing, Yandex, Seznam, Naver)
// that the site's pages have changed: every address of the live sitemap, with
// the key whose file web/site/<key>.txt serves at the site's root.
// Run after a deploy (the CI's deploy job does).
// usage: node tools/indexnow.mjs
import { readdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const HOST = 'dlq-lang.org';
const ORIGIN = `https://${HOST}`;

const keys = readdirSync(join(root, 'web', 'site')).filter((f) => /^[0-9a-f]{32}\.txt$/.test(f));
if (keys.length !== 1) throw new Error(`expected one IndexNow key file in web/site, found ${keys.length}`);
const key = keys[0].slice(0, -'.txt'.length);

const sitemap = await (await fetch(`${ORIGIN}/sitemap.xml`)).text();
const urlList = [...sitemap.matchAll(/<loc>([^<]+)<\/loc>/g)].map((m) => m[1]);
if (urlList.length === 0) throw new Error('the live sitemap lists no pages');

const res = await fetch('https://api.indexnow.org/indexnow', {
  method: 'POST',
  headers: { 'Content-Type': 'application/json; charset=utf-8' },
  body: JSON.stringify({ host: HOST, key, keyLocation: `${ORIGIN}/${key}.txt`, urlList }),
});
// 200 and 202 are both accepted; 202 means the key is still being checked
if (res.status !== 200 && res.status !== 202) {
  throw new Error(`IndexNow answered ${res.status}: ${await res.text()}`);
}
console.log(`IndexNow: ${urlList.length} pages sent, answer ${res.status}`);
