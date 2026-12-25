// Z_4 as the finest level, n = 4m (notes/problems/bci-4m.md, section 6): the 4-point fibres x + mZ_n
// (orbits of t^m). For each regular element of the web group that keeps them: the maps between fibres
// in the coordinate j of x + j m (T translation, R y -> -y + b, X other), and rho = what c^m adds on each
// fibre. "normalised" counts the elements whose maps are all T or R (the form after a Sylow step) for
// which rho differs between a note fibre and a block fibre joined by a non-constant row, and says
// whether those rows are 2-periodic (as Lemma S predicts) or not.
// usage: node scripts/bci_4m_last_level.js N all|'[[chord],...]'   (all: connected aperiodic chords)
'use strict';
const { autGroup } = require(require('path').join(__dirname,'bci_web_aut.js'));
const n=+process.argv[2],mode=process.argv[3];const V=2*n,m=n/4;const CAP=200000;
const key=f=>String.fromCharCode(...f);const gcd=(a,b)=>b?gcd(b,a%b):a;const md=(x,k)=>((x%k)+k)%k;
function elements(gens){const id=[...Array(V).keys()];const seen=new Map([[key(id),id]]);const q=[id];for(let i=0;i<q.length;i++){const f=q[i];for(const g of gens){const h=new Array(V);for(let x=0;x<V;x++)h[x]=g[f[x]];const k=key(h);if(!seen.has(k)){if(seen.size>=CAP)return null;seen.set(k,h);q.push(h)}}}return q}
function isRegular(c){let y=0;for(let i=1;i<n;i++){y=c[y];if(y===0)return false}if(c[y]!==0)return false;y=n;for(let i=1;i<n;i++){y=c[y];if(y===n)return false}return c[y]===n}
const jj=x=>{ // coordinate of x in its fibre: x = base + j m, base = x mod m; j = ((x - base)/m)
  return Math.floor(x/m)};// x in [0,n): x = (x mod m) + m*floor(x/m)
function fibreMaps(c,o){const types={};for(let b=0;b<m;b++){const f=[0,1,2,3].map(j=>c[o+b+j*m]-o);const base=f[0]%m;if(f.some(y=>y%m!==base))return null;const J=f.map(jj);
  let t='X';if(J.every((v,j)=>v===md(J[0]+j,4)))t='T';else if(J.every((v,j)=>v===md(J[0]-j,4)))t='R';types[t]=(types[t]||0)+1}return types}
const aperiodic=A=>{const S=new Set(A);for(let e=1;e<n;e++)if(n%e===0&&A.every(a=>S.has((a+e)%n)))return false;return true};
const connected=A=>{let g=0;for(const a of A)g=gcd(g,md(a-A[0],n));return gcd(g,n)===1};
const chords=[];if(mode==='all'){for(let msk=1;msk<1<<n;msk+=2){const A=[];for(let x=0;x<n;x++)if(msk>>x&1)A.push(x);if(A.length>=2&&2*A.length<=n&&aperiodic(A)&&connected(A))chords.push(A)}}else chords.push(...JSON.parse(mode));
const agg={};const add=k=>agg[k]=(agg[k]||0)+1;let ex=0;
for(const A of chords){const {order,gens}=autGroup(n,A);const G=elements(gens);if(!G){add('skipped');continue}const S=new Set(A);
 for(const c of G){if(!isRegular(c))continue;const tn=fibreMaps(c,0),tb=fibreMaps(c,n);if(!tn||!tb){add('does not keep the 4-point fibres');continue}
  add('keeps; note fibre maps '+Object.keys(tn).sort().join('')+', block '+Object.keys(tb).sort().join(''));
  // rho: c^m on note fibre b: j -> j + rho
  let cm=[...Array(V).keys()];for(let i=0;i<m;i++)cm=cm.map(x=>c[x]);
  const rhoN=[],rhoB=[];for(let b=0;b<m;b++){rhoN.push(md(jj(cm[b])-0,4));rhoB.push(md(jj(cm[n+b]-n),4))}
  // a non-constant row: position D in Z_m (note fibre b, block fibre b + D), row = {j : D + j m in A}
  const norm=Object.keys(tn).every(k=>k!=='X')&&Object.keys(tb).every(k=>k!=='X');let mis=false,misPer=false,misNon=false;for(let b=0;b<m;b++)for(let D=0;D<m;D++){const row=[0,1,2,3].filter(j=>S.has(md(D+j*m,n)));if(row.length===0||row.length===4)continue;
   if(rhoN[b]!==rhoB[(b+D)%m]){mis=true;const per2=row.every(j=>row.includes((j+2)%4));if(per2)misPer=true;else misNon=true}}
  if(mis&&norm){add('normalised (maps in D_4): rho differs across a non-constant row; rows 2-periodic: '+misPer+', rows not 2-periodic: '+misNon);if(ex++<3)console.log('example',JSON.stringify(A),'rhoN',rhoN.join(''),'rhoB',rhoB.join(''))}}}
console.log(n,chords.length,JSON.stringify(agg,null,1));
