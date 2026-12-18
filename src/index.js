// বন্ধুমহল — Cloudflare Workers সংস্করণ (ফ্রি, কার্ড ছাড়া)
// Storage: KV binding "DB" থাকলে সব তথ্য KV-তে থাকে; না থাকলে মেমোরিতে (রিস্টার্টে মুছে যাবে)।
// One-time owner setup code, stored only as a hash (same hash as the Node version).
const OWNER_SETUP = { salt: 'bb042dcf7d5265a6e3b5ee9acf67e319', hash: 'd9e24027f5f74b9f731e18e5f779651e0439e62e068ede86aaae772b116d5fa272a0062d0785e31f2e80c6e20829a8414aa5f55845a2212f9e6094f54e4cbc54' };

let memoryDb = null;
const emptyDb = () => ({ members: [], posts: [], comments: [], likes: [], messages: [], owner: null, sessions: {} });

async function loadDb(env) {
  if (env && env.DB) {
    try { const raw = await env.DB.get('db'); if (raw) return Object.assign(emptyDb(), JSON.parse(raw)); } catch (e) {}
    return emptyDb();
  }
  if (!memoryDb) memoryDb = emptyDb();
  return memoryDb;
}
async function saveDb(env, db) {
  if (env && env.DB) { try { await env.DB.put('db', JSON.stringify(db)); } catch (e) {} }
  else memoryDb = db;
}

// --- crypto helpers ---
const enc = new TextEncoder();
function hex(buf) { return [...new Uint8Array(buf)].map(b => b.toString(16).padStart(2, '0')).join(''); }
function unhex(s) { const a = new Uint8Array(s.length / 2); for (let i = 0; i < a.length; i++) a[i] = parseInt(s.substr(i * 2, 2), 16); return a; }
function randHex(n) { const a = new Uint8Array(n); crypto.getRandomValues(a); return hex(a.buffer); }
function timingEq(a, b) { if (a.length !== b.length) return false; let d = 0; for (let i = 0; i < a.length; i++) d |= a.charCodeAt(i) ^ b.charCodeAt(i); return d === 0; }
function id() { return Date.now().toString(36) + randHex(4); }
function token() { return randHex(24); }

async function pbkdf2(pw, saltHex, iterations = 100000) {
  const key = await crypto.subtle.importKey('raw', enc.encode(String(pw)), 'PBKDF2', false, ['deriveBits']);
  const bits = await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt: unhex(saltHex), iterations }, key, 512);
  return hex(bits);
}
async function newPw(pw) { const salt = randHex(16); return { salt, hash: await pbkdf2(pw, salt), algo: 'pbkdf2' }; }
async function checkPw(pw, rec) { if (!rec) return false; return timingEq(await pbkdf2(pw, rec.salt), rec.hash); }

// scrypt verification (Node crypto.scryptSync defaults: N=16384, r=8, p=1, dkLen=64)
// Needed only to verify the one-time owner setup code hash carried over from the Node version.
async function pbkdf2Raw(pwBytes, saltBytes, dkLen) {
  const key = await crypto.subtle.importKey('raw', pwBytes, 'PBKDF2', false, ['deriveBits']);
  const bits = await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt: saltBytes, iterations: 1 }, key, dkLen * 8);
  return new Uint8Array(bits);
}
function salsa208(B) { // B: Uint32Array(16), in place
  const x = new Uint32Array(B);
  const R = (a, b) => (a << b) | (a >>> (32 - b));
  for (let i = 0; i < 8; i += 2) {
    x[4] ^= R((x[0] + x[12]) >>> 0, 7); x[8] ^= R((x[4] + x[0]) >>> 0, 9); x[12] ^= R((x[8] + x[4]) >>> 0, 13); x[0] ^= R((x[12] + x[8]) >>> 0, 18);
    x[9] ^= R((x[5] + x[1]) >>> 0, 7); x[13] ^= R((x[9] + x[5]) >>> 0, 9); x[1] ^= R((x[13] + x[9]) >>> 0, 13); x[5] ^= R((x[1] + x[13]) >>> 0, 18);
    x[14] ^= R((x[10] + x[6]) >>> 0, 7); x[2] ^= R((x[14] + x[10]) >>> 0, 9); x[6] ^= R((x[2] + x[14]) >>> 0, 13); x[10] ^= R((x[6] + x[2]) >>> 0, 18);
    x[3] ^= R((x[15] + x[11]) >>> 0, 7); x[7] ^= R((x[3] + x[15]) >>> 0, 9); x[11] ^= R((x[7] + x[3]) >>> 0, 13); x[15] ^= R((x[11] + x[7]) >>> 0, 18);
    x[1] ^= R((x[0] + x[3]) >>> 0, 7); x[2] ^= R((x[1] + x[0]) >>> 0, 9); x[3] ^= R((x[2] + x[1]) >>> 0, 13); x[0] ^= R((x[3] + x[2]) >>> 0, 18);
    x[6] ^= R((x[5] + x[4]) >>> 0, 7); x[7] ^= R((x[6] + x[5]) >>> 0, 9); x[4] ^= R((x[7] + x[6]) >>> 0, 13); x[5] ^= R((x[4] + x[7]) >>> 0, 18);
    x[11] ^= R((x[10] + x[9]) >>> 0, 7); x[8] ^= R((x[11] + x[10]) >>> 0, 9); x[9] ^= R((x[8] + x[11]) >>> 0, 13); x[10] ^= R((x[9] + x[8]) >>> 0, 18);
    x[12] ^= R((x[15] + x[14]) >>> 0, 7); x[13] ^= R((x[12] + x[15]) >>> 0, 9); x[14] ^= R((x[13] + x[12]) >>> 0, 13); x[15] ^= R((x[14] + x[13]) >>> 0, 18);
  }
  for (let i = 0; i < 16; i++) B[i] = (B[i] + x[i]) >>> 0;
}
function blockMix(B, r) { // B: Uint32Array(32*r)
  const X = new Uint32Array(B.slice((2 * r - 1) * 16, 2 * r * 16));
  const Y = new Uint32Array(32 * r);
  for (let i = 0; i < 2 * r; i++) {
    for (let j = 0; j < 16; j++) X[j] ^= B[i * 16 + j];
    salsa208(X);
    Y.set(X, i * 16);
  }
  const out = new Uint32Array(32 * r);
  for (let i = 0; i < r; i++) out.set(Y.slice(2 * i * 16, (2 * i + 1) * 16), i * 16);
  for (let i = 0; i < r; i++) out.set(Y.slice((2 * i + 1) * 16, (2 * i + 2) * 16), (r + i) * 16);
  return out;
}
async function scryptHex(pw, saltString) {
  const N = 16384, r = 8, p = 1, dkLen = 64;
  const pwBytes = enc.encode(String(pw));
  // Node passes the salt as a string -> UTF-8 bytes of the hex string itself.
  const saltBytes = enc.encode(saltString);
  let B = await pbkdf2Raw(pwBytes, saltBytes, p * 128 * r);
  for (let i = 0; i < p; i++) {
    let chunk = new Uint32Array(B.buffer.slice(i * 128 * r, (i + 1) * 128 * r));
    const V = [];
    for (let j = 0; j < N; j++) { V.push(chunk); chunk = blockMix(chunk, r); }
    for (let j = 0; j < N; j++) {
      const idx = chunk[(2 * r - 1) * 16] % N;
      for (let k = 0; k < chunk.length; k++) chunk[k] ^= V[idx][k];
      chunk = blockMix(chunk, r);
    }
    B.set(new Uint8Array(chunk.buffer), i * 128 * r);
  }
  const dk = await pbkdf2Raw(pwBytes, B, dkLen);
  return hex(dk.buffer);
}
async function checkSetupCode(code) {
  return timingEq(await scryptHex(String(code || '').trim().toUpperCase(), OWNER_SETUP.salt), OWNER_SETUP.hash);
}

// --- app ---
function json(code, obj) { return new Response(JSON.stringify(obj), { status: code, headers: { 'Content-Type': 'application/json; charset=utf-8' } }); }
function publicMember(m) { return { id: m.id, name: m.name, identifier: m.identifier, dob: m.dob, gender: m.gender, blocked: !!m.blocked, createdAt: m.createdAt }; }

async function handleApi(request, env, url) {
  const p = url.pathname;
  const db = await loadDb(env);
  const save = () => saveDb(env, db);
  let b = {};
  if (request.method === 'POST') { try { b = await request.json(); } catch (e) { b = {}; } }
  const authToken = (request.headers.get('authorization') || '').replace('Bearer ', '');
  const me = db.sessions[authToken] || null;
  const isOwner = me && me.role === 'owner';
  const member = me && me.role === 'member' ? db.members.find(m => m.id === me.id) : null;

  try {
    if (p === '/api/signup' && request.method === 'POST') {
      const { name, identifier, password, dob, gender } = b;
      if (!name || !identifier || !password || password.length < 6) return json(400, { error: 'নাম, মোবাইল/ইমেইল আর কমপক্ষে ৬ অক্ষরের পাসওয়ার্ড লাগবে।' });
      if (db.members.some(m => m.identifier.toLowerCase() === String(identifier).toLowerCase())) return json(400, { error: 'এই মোবাইল/ইমেইল দিয়ে আগেই অ্যাকাউন্ট আছে। লগইন করুন।' });
      const m = { id: id(), name, identifier, pw: await newPw(password), dob: dob || '', gender: gender || '', blocked: false, createdAt: Date.now() };
      db.members.push(m);
      const t = token(); db.sessions[t] = { role: 'member', id: m.id }; await save();
      return json(200, { token: t, member: publicMember(m) });
    }
    if (p === '/api/login' && request.method === 'POST') {
      const m = db.members.find(x => x.identifier.toLowerCase() === String(b.identifier || '').toLowerCase());
      if (!m || !(await checkPw(b.password || '', m.pw))) return json(401, { error: 'মোবাইল/ইমেইল বা পাসওয়ার্ড ভুল।' });
      if (m.blocked) return json(403, { error: 'আপনার অ্যাকাউন্ট বন্ধ করা হয়েছে।' });
      const t = token(); db.sessions[t] = { role: 'member', id: m.id }; await save();
      return json(200, { token: t, member: publicMember(m) });
    }
    if (p === '/api/logout' && request.method === 'POST') { delete db.sessions[authToken]; await save(); return json(200, { ok: true }); }
    if (p === '/api/me') { if (isOwner) return json(200, { role: 'owner' }); if (member) return json(200, { role: 'member', member: publicMember(member) }); return json(401, { error: 'লগইন করুন।' }); }

    if (p === '/api/feed') {
      const posts = db.posts.slice().reverse().map(post => ({
        ...post,
        authorName: (db.members.find(m => m.id === post.authorId) || {}).name || 'মেম্বার',
        likeCount: db.likes.filter(l => l.postId === post.id).length,
        likedByMe: member ? db.likes.some(l => l.postId === post.id && l.memberId === member.id) : false,
        comments: db.comments.filter(c => c.postId === post.id).map(c => ({ ...c, authorName: (db.members.find(m => m.id === c.authorId) || {}).name || 'মেম্বার' }))
      }));
      return json(200, { posts });
    }
    if (p === '/api/posts' && request.method === 'POST') {
      if (!member) return json(401, { error: 'পোস্ট করতে লগইন করুন।' });
      if (!b.text || !String(b.text).trim()) return json(400, { error: 'কিছু লিখুন।' });
      const post = { id: id(), authorId: member.id, text: String(b.text).slice(0, 2000), createdAt: Date.now() };
      db.posts.push(post); await save(); return json(200, { post });
    }
    if (p === '/api/like' && request.method === 'POST') {
      if (!member) return json(401, { error: 'লগইন করুন।' });
      const i = db.likes.findIndex(l => l.postId === b.postId && l.memberId === member.id);
      if (i >= 0) db.likes.splice(i, 1); else db.likes.push({ postId: b.postId, memberId: member.id });
      await save(); return json(200, { ok: true });
    }
    if (p === '/api/comment' && request.method === 'POST') {
      if (!member) return json(401, { error: 'লগইন করুন।' });
      if (!b.text || !String(b.text).trim()) return json(400, { error: 'মন্তব্য লিখুন।' });
      const c = { id: id(), postId: b.postId, authorId: member.id, text: String(b.text).slice(0, 1000), createdAt: Date.now() };
      db.comments.push(c); await save(); return json(200, { comment: c });
    }
    if (p === '/api/members') {
      if (!member && !isOwner) return json(401, { error: 'লগইন করুন।' });
      return json(200, { members: db.members.filter(m => !member || m.id !== member.id).map(publicMember) });
    }
    if (p === '/api/messages' && request.method === 'GET') {
      if (!member) return json(401, { error: 'লগইন করুন।' });
      const other = url.searchParams.get('with');
      const msgs = db.messages.filter(m => (m.from === member.id && m.to === other) || (m.from === other && m.to === member.id));
      return json(200, { messages: msgs });
    }
    if (p === '/api/messages' && request.method === 'POST') {
      if (!member) return json(401, { error: 'লগইন করুন।' });
      if (!b.to || !b.text) return json(400, { error: 'বার্তা লিখুন।' });
      const msg = { id: id(), from: member.id, to: b.to, text: String(b.text).slice(0, 2000), createdAt: Date.now() };
      db.messages.push(msg); await save(); return json(200, { message: msg });
    }

    // Owner master login
    if (p === '/api/owner/status') return json(200, { setupDone: !!db.owner });
    if (p === '/api/owner/setup' && request.method === 'POST') {
      if (db.owner) return json(400, { error: 'মাস্টার পাসওয়ার্ড আগেই বসানো আছে।' });
      if (!(await checkSetupCode(b.setupCode))) return json(401, { error: 'সেটআপ কোড ভুল। শুধু সাইটের মালিকই মাস্টার পাসওয়ার্ড বসাতে পারবেন।' });
      if (!b.password || b.password.length < 8) return json(400, { error: 'কমপক্ষে ৮ অক্ষরের মাস্টার পাসওয়ার্ড দিন।' });
      db.owner = { pw: await newPw(b.password), createdAt: Date.now() };
      const t = token(); db.sessions[t] = { role: 'owner' }; await save();
      return json(200, { token: t });
    }
    if (p === '/api/owner/login' && request.method === 'POST') {
      if (!db.owner) return json(400, { error: 'আগে মাস্টার পাসওয়ার্ড বসান।' });
      if (!(await checkPw(b.password || '', db.owner.pw))) return json(401, { error: 'মাস্টার পাসওয়ার্ড ভুল।' });
      const t = token(); db.sessions[t] = { role: 'owner' }; await save();
      return json(200, { token: t });
    }
    if (p.startsWith('/api/admin/')) {
      if (!isOwner) return json(403, { error: 'শুধু মালিকের জন্য।' });
      if (p === '/api/admin/data') return json(200, {
        counts: { members: db.members.length, posts: db.posts.length, comments: db.comments.length, messages: db.messages.length },
        members: db.members.map(publicMember),
        posts: db.posts.slice().reverse().map(post => ({ ...post, authorName: (db.members.find(m => m.id === post.authorId) || {}).name || 'মেম্বার' })),
        comments: db.comments.slice().reverse().map(c => ({ ...c, authorName: (db.members.find(m => m.id === c.authorId) || {}).name || 'মেম্বার' }))
      });
      if (p === '/api/admin/delete-post') { db.posts = db.posts.filter(x => x.id !== b.id); db.comments = db.comments.filter(x => x.postId !== b.id); db.likes = db.likes.filter(x => x.postId !== b.id); await save(); return json(200, { ok: true }); }
      if (p === '/api/admin/delete-comment') { db.comments = db.comments.filter(x => x.id !== b.id); await save(); return json(200, { ok: true }); }
      if (p === '/api/admin/block-member') { const m = db.members.find(x => x.id === b.id); if (m) { m.blocked = !m.blocked; if (m.blocked) Object.keys(db.sessions).forEach(t => { if (db.sessions[t].id === m.id) delete db.sessions[t]; }); } await save(); return json(200, { ok: true }); }
      if (p === '/api/admin/remove-member') { db.members = db.members.filter(x => x.id !== b.id); await save(); return json(200, { ok: true }); }
      if (p === '/api/admin/change-password') {
        if (!(await checkPw(b.current || '', db.owner.pw))) return json(401, { error: 'বর্তমান পাসওয়ার্ড ভুল।' });
        if (!b.next || b.next.length < 8) return json(400, { error: 'নতুন পাসওয়ার্ড কমপক্ষে ৮ অক্ষরের হতে হবে।' });
        db.owner.pw = await newPw(b.next); await save(); return json(200, { ok: true });
      }
    }
    return json(404, { error: 'পাওয়া যায়নি।' });
  } catch (e) { return json(500, { error: 'সার্ভারে সমস্যা হয়েছে।' }); }
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.pathname.startsWith('/api/')) return handleApi(request, env, url);
    if (env && env.ASSETS) return env.ASSETS.fetch(request);
    return new Response('বন্ধুমহল', { headers: { 'Content-Type': 'text/html; charset=utf-8' } });
  }
};
// exported for local tests only
export const _test = { scryptHex, checkSetupCode, handleApi };
