// Candidates for the conjecture of MusicConjectures/Paths/SymmetricChords.lean.
// Usage: node scripts/symmetric_chords.js K FROM TO > candidates.txt
// For each n in FROM..TO, every connected chord of K notes on n notes, one per class under the maps
// x -> u x + t, whose graph has as many closed walks of 4 steps, and of 6 steps, through every edge.
// An arc-transitive graph passes this test; scripts/symmetric_chords.py decides which ones are.
// A line "# K n" says that n is finished. An enumeration, not a proof.
const [k,A,B]=process.argv.slice(2).map(Number); const gcd=(a,b)=>b?gcd(b,a%b):a;
for(let n=A;n<=B;n++){ const U=[];for(let u=1;u<n;u++)if(gcd(u,n)==1)U.push(u); const s=new Int32Array(k),d=new Int32Array(n),w=new Int32Array(n),seen=new Set();
 const f=x=>{let r=0;for(let j=0;j<k;j++){let e=x-s[j];if(e<0)e+=n;r+=d[e];}return r;};
 const h=x=>{let r=0;for(let e=0;e<n;e++)if(d[e]){let y=x-e;if(y<0)y+=n;r+=d[e]*w[y];}return r;};
 const test=()=>{ d.fill(0);for(let i=0;i<k;i++)for(let j=0;j<k;j++){let e=s[i]-s[j];if(e<0)e+=n;d[e]++;}
  const w0=f(s[0]);for(let i=1;i<k;i++)if(f(s[i])!=w0)return;
  let g=n;for(let i=0;i<k;i++)g=gcd(g,s[i]);if(g!=1)return;
  for(let x=0;x<n;x++)w[x]=f(x);const z=h(s[0]);for(let i=1;i<k;i++)if(h(s[i])!=z)return;
  let best=null;for(const u of U)for(let a=0;a<k;a++){const v=Array.from(s,x=>u*((x+n-s[a])%n)%n).sort((p,q)=>p-q);if(!best||v.some((x,i)=>x!=best[i])&&(()=>{for(let i=0;i<k;i++)if(v[i]!=best[i])return v[i]<best[i];})())best=v;}
  const K=best.join(' ');if(!seen.has(K)){seen.add(K);console.log(k,n,K);} };
 const rec=(i,lo)=>{if(i==k)return test();for(let x=lo;x<=n-(k-i);x++){s[i]=x;rec(i+1,x+1);}};
 rec(1,1);console.log('#',k,n);}
