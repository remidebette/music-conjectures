// Negative controls for notes/problems/bci-4m.md (section 6): on a note clock with 8 | n, the regular
// elements of the web group that are not conjugate in it to the translations (Babai failures), with
// their action on the classes mod 2, mod 4 and mod 8 of notes / blocks (+r translation, u x + b affine,
// X other). The group is listed element by element (at most 2·10^6).
// usage: node scripts/bci_4m_negative.js N '[[chord],...]'
//   e.g. node scripts/bci_4m_negative.js 8 '[[0,1,2,5],[0,1,3,4]]'
'use strict';
const { autGroup } = require(require('path').join(__dirname,'bci_web_aut.js'));
const n=+process.argv[2];const chords=JSON.parse(process.argv[3]);const V=2*n;const CAP=2e6;
const key=f=>String.fromCharCode(...f);
function elements(gens){const id=[...Array(V).keys()];const seen=new Map([[key(id),id]]);const q=[id];for(let i=0;i<q.length;i++){const f=q[i];for(const g of gens){const h=new Array(V);for(let x=0;x<V;x++)h[x]=g[f[x]];const k=key(h);if(!seen.has(k)){if(seen.size>=CAP)return null;seen.set(k,h);q.push(h)}}}return q}
function regularKey(c){const s=[0];for(let i=1;i<n;i++){const y=c[s[i-1]];if(y===0)return null;s.push(y)}if(c[s[n-1]]!==0)return null;const r=[n];for(let i=1;i<n;i++){const y=c[r[i-1]];if(y===n)return null;r.push(y)}if(c[r[n-1]]!==n)return null;const j=s.indexOf(1);const f=new Array(V);for(let i=0;i<n;i++){f[s[i]]=s[(i+j)%n];f[r[i]]=r[(i+j)%n]}return key(f)}
function classMap(c,o,q){const f=new Array(q).fill(-1);for(let x=0;x<n;x++){const a=x%q,b=(c[o+x]-o)%q;if(f[a]<0)f[a]=b;else if(f[a]!==b)return null}return f}
const gcd=(a,b)=>b?gcd(b,a%b):a;
function typ(f){if(!f)return '-';const q=f.length;for(let u=1;u<q;u++){if(gcd(u,q)!==1)continue;let ok=true;for(let a=0;a<q;a++)if(f[a]!==(u*a+f[0])%q)ok=false;if(ok)return (u===1?'+':u+'x+')+f[0]}return 'X['+f.join('')+']'}
for(const A of chords){const {order,gens}=autGroup(n,A);const G=elements(gens);const t=[];for(let x=0;x<n;x++)t.push((x+1)%n);for(let x=0;x<n;x++)t.push(n+(x+1)%n);
 const conj=new Set();const reg=new Map();
 for(const g of G){const k=regularKey(g);if(k!==null&&!reg.has(k))reg.set(k,g);const inv=new Array(V);for(let x=0;x<V;x++)inv[g[x]]=x;const c=new Array(V);for(let x=0;x<V;x++)c[x]=g[t[inv[x]]];conj.add(regularKey(c))}
 const bad=[...reg.entries()].filter(([k])=>!conj.has(k)).map(([,g])=>g);
 const tally={};for(const g of bad){const s=[2,4,8].map(q=>typ(classMap(g,0,q))+'/'+typ(classMap(g,n,q))).join(' | ');tally[s]=(tally[s]||0)+1}
 // among bad ones, is there one with equal translations mod 4 on both sides (Lemma M holds) ?
 console.log(JSON.stringify(A),'|G|='+order,'regular subgroups',reg.size,'conjugate to T',conj.size,'not conjugate',bad.length);
 for(const k in tally)console.log('   ',k,'x',tally[k]);}
