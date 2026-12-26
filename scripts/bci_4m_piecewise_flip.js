// Flips that translate each class mod 4 (notes/problems/bci-4m.md, section 6): notes x -> x + a_s, blocks
// y -> y + b_s (s the class mod 4 of x or y), a_s = 0 and b_s = -2s mod 4, so that the block classes go
// s -> -s. A chord kept by such a map is a union of classes of the relation a ~ a + b_{s+d} - a_s
// (d = a mod 4, every s). Every choice with a_0 = 0 when there are at most LIM, else LIM random ones;
// counts the unions that are aperiodic and connected (at most n/2 notes). Calibrated on 24, where such
// flips exist.
// usage: node scripts/bci_4m_piecewise_flip.js N [LIM] [seed]
'use strict';
const n=+process.argv[2],LIM=+(process.argv[3]||1e7);let seed=+(process.argv[4]||1);
const rnd=()=>{seed=(seed+0x6d2b79f5)|0;let t=Math.imul(seed^(seed>>>15),1|seed);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296};
const q=n/4,md=x=>((x%n)+n)%n,gcd=(a,b)=>b?gcd(b,a%b):a;
const divs=[];for(let e=1;e<n;e++)if(n%e===0)divs.push(e);
const total=q**7;const full=total<=LIM;let runs=0,good=0;const found=new Set();
const par=new Int32Array(n);const F=a=>{while(par[a]!==a){par[a]=par[par[a]];a=par[a]}return a};
function test(a,b){for(let i=0;i<n;i++)par[i]=i;
 for(let x=0;x<n;x++){const d=x%4;for(let s=0;s<4;s++){const y=md(x+b[(s+d)%4]-a[s]);const u=F(x),v=F(y);if(u!==v)par[u]=v}}
 const cl=new Map();for(let x=0;x<n;x++){const k=F(x);if(!cl.has(k))cl.set(k,[]);cl.get(k).push(x)}
 const C=[...cl.values()];if(C.length<2)return;const tries=C.length<=14?(1<<C.length):6000;
 for(let t=1;t<tries;t++){const A=[];C.forEach((c,i)=>{if(C.length<=14?(t>>i&1):rnd()<0.5)A.push(...c)});if(!A.length||A.length===n||2*A.length>n)continue;
  const S=new Set(A);let per=false;for(const e of divs)if(A.every(v=>S.has((v+e)%n))){per=true;break}if(per)continue;
  let g=0;for(const v of A)g=gcd(g,md(v-A[0]));if(gcd(g,n)!==1)continue;good++;if(found.size<4)found.add(A.sort((u,v)=>u-v).join(','))}}
const a=[0,0,0,0],b=[0,0,0,0];
if(full){const idx=new Array(7).fill(0);for(let k=0;k<total;k++){let r=k;for(let i=0;i<7;i++){idx[i]=r%q;r=Math.floor(r/q)}
  a[1]=4*idx[0];a[2]=4*idx[1];a[3]=4*idx[2];for(let s=0;s<4;s++)b[s]=md(-2*s+4*idx[3+s]);runs++;test(a,b)}}
else for(let k=0;k<LIM;k++){a[1]=4*Math.floor(rnd()*q);a[2]=4*Math.floor(rnd()*q);a[3]=4*Math.floor(rnd()*q);for(let s=0;s<4;s++)b[s]=md(-2*s+4*Math.floor(rnd()*q));runs++;test(a,b)}
console.log(JSON.stringify({n,full,runs,aperiodicConnectedChords:good}));for(const f of found)console.log('  ',f);
