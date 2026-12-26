// The classes mod 4 under the regular elements of a web group, n = 4m (notes/problems/bci-4m.md,
// section 6). For each aperiodic chord, the group G of its web (side-preserving automorphisms,
// scripts/bci_web_aut.js) is listed element by element, or sampled (SAMPLE elements, environment) when
// larger than CAP. Every regular element (an n-cycle on notes and on blocks) is classified by its action
// on the classes mod Q (environment, default 4) of notes and of blocks: T<r> a translation by r, R<b>
// (Q = 4) y -> -y + b, A<u>+<b> an affine map u y + b, X other, none if it does not keep the classes.
// Also counted over all elements of G: M2 (fixes every note class, moves block classes by 2) and FLIP (a
// translation of the note classes with y -> -y + b on block classes, or the reverse). A chord is printed
// when some regular element has two different translations (Lemma M fails there) or G has a FLIP.
// usage: node scripts/bci_4m_classes.js N all|mixK|'[[chord],...]' [CAP] [seed]
//   all: every aperiodic chord holding 0 of at most n/2 notes (CONN=1: connected ones only);
//   mixK: K connected aperiodic chords from structured samplers. TL (environment): seconds, then stop.
//   e.g. CONN=1 node scripts/bci_4m_classes.js 12 all ;  node scripts/bci_4m_classes.js 20 mix300 100000 1
// the classes mod 4 (the Z_4 level).
'use strict';
const { autGroup } = require(require('path').join(__dirname,'bci_web_aut.js'));
const n=+process.argv[2], mode=process.argv[3]||'all'; const CAP=+(process.argv[4]||200000); let seed=+(process.argv[5]||1);
const SAMPLE=+(process.env.SAMPLE||20000);
const rnd=()=>{seed=(seed+0x6d2b79f5)|0;let t=Math.imul(seed^(seed>>>15),1|seed);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296};
const ri=k=>Math.floor(rnd()*k);
const V=2*n, m=n/4; const QQ=+(process.env.Q||4);
const gcd=(a,b)=>b?gcd(b,a%b):a;
const key=f=>String.fromCharCode(...f);
function elements(gens){const id=[...Array(V).keys()];const seen=new Map([[key(id),id]]);const q=[id];
 for(let i=0;i<q.length;i++){const f=q[i];for(const g of gens){const h=new Array(V);for(let x=0;x<V;x++)h[x]=g[f[x]];const k=key(h);if(!seen.has(k)){if(seen.size>=CAP)return null;seen.set(k,h);q.push(h)}}}return q}
function isRegular(c){let y=0;for(let i=1;i<n;i++){y=c[y];if(y===0)return false}if(c[y]!==0)return false;y=n;for(let i=1;i<n;i++){y=c[y];if(y===n)return false}return c[y]===n}
// class map mod q on side o (0 notes, n blocks): returns array of length q or null
function classMap(c,o,q){const f=new Array(q).fill(-1);for(let x=0;x<n;x++){const a=x%q,b=(c[o+x]-o)%q;if(f[a]<0)f[a]=b;else if(f[a]!==b)return null}return f}
function z4type(f){if(!f)return 'none';const r=(f[0])%4; // translation?
 let tr=true;for(let a=0;a<4;a++)if(f[a]!==(a+f[0])%4)tr=false; if(tr)return 'T'+f[0];
 let ng=true;for(let a=0;a<4;a++)if(f[a]!==(f[0]-a+8)%4)ng=false; if(ng)return 'R'+f[0];
 return 'X'+f.join('');}
function zqtype(f){if(!f)return 'none';const q=f.length;let tr=true;for(let a=0;a<q;a++)if(f[a]!==(a+f[0])%q)tr=false;if(tr)return 'T'+f[0];for(const u of [...Array(q).keys()].filter(u=>gcd(u,q)===1)){let ok=true;for(let a=0;a<q;a++)if(f[a]!==(u*a+f[0])%q)ok=false;if(ok)return 'A'+u+'+'+f[0]}return 'X'}
function aperiodic(A){const S=new Set(A);for(let e=1;e<n;e++)if(n%e===0&&A.every(a=>S.has((a+e)%n)))return false;return true}
function analyse(A){const {order,gens,levels}=autGroup(n,A);let els=null;if(order<=BigInt(CAP))els=elements(gens);
 const res={};let tot=0;const add=k=>{res[k]=(res[k]||0)+1};
 const handle=g=>{const cn=classMap(g,0,4),cb=classMap(g,n,4);if(cn&&cb&&cn.every((v,a)=>v===a)&&cb.every((v,a)=>v===(a+2)%4))add('M2');if(cn&&cb){const tn=z4type(cn),tb=z4type(cb);if((tn[0]==='T'&&tb[0]==='R')||(tn[0]==='R'&&tb[0]==='T'))add('FLIP')}if(!isRegular(g))return;tot++;const fn=classMap(g,0,QQ),fb=classMap(g,n,QQ);add(zqtype(fn)+'/'+zqtype(fb))};
 if(els)for(const g of els)handle(g);else{for(let t=0;t<SAMPLE;t++){let g=levels[levels.length-1][ri(levels[levels.length-1].length)];for(let i=levels.length-2;i>=0;i--){const u=levels[i][ri(levels[i].length)];const h=new Array(V);for(let x=0;x<V;x++)h[x]=u[g[x]];g=h}handle(g)}}
 return {order:String(order),sampled:!els,regular:tot,types:res}}
const chords=[];
const connected=A=>{let g=0;for(const a of A)g=gcd(g,(a-A[0]+n)%n);return gcd(g,n)===1};
const divs=[];for(let d=2;d<n;d++)if(n%d===0)divs.push(d);
const units=[];for(let u=1;u<n;u++)if(gcd(u,n)===1)units.push(u);
const crtd=divs.filter(d=>gcd(d,n/d)===1&&d>1);
function structured(){const d=divs[ri(divs.length)],pf=rnd(),pe=rnd()*(1-pf),A=[];for(let c=0;c<d;c++){const r=rnd();if(r<pf)for(let x=c;x<n;x+=d)A.push(x);else if(r>=pf+pe)for(let x=c;x<n;x+=d)if(rnd()<0.5)A.push(x)}return A}
function tensor(){const d=crtd[ri(crtd.length)],e=n/d,A=[];for(let k=0;k<e;k++){const ty=ri(4);for(let x=k;x<n;x+=e){const pt=x%d===0;if(ty===1||(ty===2&&pt)||(ty===3&&!pt))A.push(x)}}return A}
function nested(){const u=[1,...divs][ri(divs.length+1)],ls=divs.filter(l=>u%l===0);if(!ls.length)return structured();const l=ls[ri(ls.length)],us=n/u,A=[],inner=rnd()<0.5?tensor():structured(),IS=new Set(inner);for(let x=0;x<n;x+=us)if(IS.has(x)||rnd()<0.3)A.push(x);const full=new Map();for(let x=0;x<n;x++){if(x%us===0)continue;const r=x%(n/l);if(!full.has(r))full.set(r,rnd()<0.3);if(full.get(r))A.push(x)}return A}
function orbitUnion(){const mu=units[ri(units.length)],A=new Set();for(let k=0;k<1+ri(3);k++){let x=ri(n);for(let i=0;i<n;i++){A.add(x);x=(x*mu)%n;if(A.has(x))break}}if(rnd()<0.3)A.add(ri(n));return [...A]}
// rows mod 4: A_d = lift of a chord of Z_m placed on class d, rows of one parity related by a unit
function rows4(){const B=[];for(let v=0;v<m;v++)if(rnd()<0.4)B.push(v);const A=[];const u=units[ri(units.length)];
 for(let d=0;d<4;d++){const ty=ri(5);for(let x=d;x<n;x+=4){const v=x%m;let inn;if(ty===0)inn=B.includes(v);else if(ty===1)inn=B.includes((u*v)%m);else if(ty===2)inn=!B.includes(v);else if(ty===3)inn=true;else inn=false;if(inn)A.push(x)}}return A}
const samplers=[structured,tensor,nested,orbitUnion,rows4];
if(mode==='all'){for(let msk=1;msk<1<<n;msk+=2){const A=[];for(let x=0;x<n;x++)if(msk>>x&1)A.push(x);if(A.length>=2&&2*A.length<=n&&aperiodic(A)&&(!process.env.CONN||connected(A)))chords.push(A)}}
else if(mode.startsWith('mix')){const N=+mode.slice(3);const seen=new Set();for(let t=0;chords.length<N&&t<200*N;t++){let A=[...new Set(samplers[t%samplers.length]().map(x=>((x%n)+n)%n))];if(A.length<3||A.length>n/2)continue;A.sort((a,b)=>a-b);const m0=A[0];A=A.map(x=>x-m0);if(!aperiodic(A)||!connected(A))continue;const k=A.join();if(!seen.has(k)){seen.add(k);chords.push(A)}}}
else chords.push(...JSON.parse(mode));
const agg={};let mixed=0;
const T0=Date.now();const TL=+(process.env.TL||1e9)*1000;let doneC=0;for(const A of chords){if(Date.now()-T0>TL)break;doneC++;const r=analyse(A);let big=false;for(const k in r.types){agg[k]=(agg[k]||0)+r.types[k];const [a,b]=k.split('/');if(k==='FLIP'||(a[0]==='T'&&b[0]==='T'&&a!==b))big=true}
 if(big||process.env.V){mixed++;if(mixed<=40)console.log(JSON.stringify(A),r.order,r.sampled?'S':'',JSON.stringify(r.types))}}
console.log('n',n,'chords',chords.length,'checked',doneC,'with differing note/block class action',mixed);console.log(JSON.stringify(agg));
