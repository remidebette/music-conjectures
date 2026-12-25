// End-to-end run of the general-k BCI argument for n = 2m, m = P1·…·Pk odd squarefree
// (notes/problems/bci-2m-squarefree-proof.md, proof order at its top; read-only: nothing here is
// used by a proof). Written for the end-to-end referee reading of that text, then merged with its
// k = 5 variant; the logic is unchanged.
// From a regular c' in normal form and an aperiodic chord it preserves, the script applies only
// the maps the text builds and checks that they end at t:
//   - c' = (π, π') t (π, π')^{-1}, π, π' uniform on notes and blocks (at each level a multiplier
//     and a shift that are functions of chosen coarser coordinates), so c' is regular, uniform and
//     keeps every fibre system;
//   - chords: unions of difference classes of <t, c'> (base points all notes up to 3000 notes,
//     400 sampled up to 20000, 120 above), some rows made constant in y_j by closures, density
//     varied; only aperiodic proper chords that c' keeps are used;
//   - 6.2*_l at every level l >= 2 (sampled pairs of N*_l), at the start and after each level's
//     class step;
//   - the bottom level (section 8.4): m_0 m_1 = 1, a mixed half is constant, case (a) (Ψ = Δ on
//     M), case (b) (Gap 1: Ψ = Δ_N^x ∘ Ψ_M, N = p_2⋯p_{k−1}, e = ∏_{l∈L1} p_l, x = (1 − e)/2),
//     case (c) only with m = 1; then y_1-multipliers 1;
//   - at each level i: an explicit averaging word in t and c' in place of Schur–Zassenhaus
//     (κ = ∏_x (t^{xE} c'^{−xE})^b), the pair of translations α_i, β_i, α_i = β_i (8.3), and the
//     power c'^u acting as t below;
//   - at each level 2 <= i <= k, for each prime ℓ of p_i − 1: Lemma Tr (a) or (b) (powers
//     of products of the Φ_x = t^x c'^{−x}), then Lemma Q's map Ψ_ℓ (the ℓ-part ξ_r of Φ_{x_r} on
//     the piece P_r at y_i and at L_in^P \ L_B^P, the identity elsewhere), the ℓ-part of ρ
//     constant after it (at i = k the script uses the same maps in place of the twist and
//     fibre lemmas of section 8.1);
//   - every conjugator is a web automorphism (all edges up to 20000 notes, 600 sampled notes
//     above), and at the end c' = t at every point.
// Tags count the configurations met (cases (a), (b), (b) with L1, Lemma Q active per level and ℓ,
// L_c^P non-empty, an N*_i-row joining two clusters: the shape of the repaired (F7)).
// Limits: c' is a conjugate of t by construction, so a solution exists; the DMMS chain and the
// normalisations before normal form are not run; with k = 5 the automorphism checks sample edges
// (the final comparison with t is complete).
// usage: node scripts/bci_2m_end_to_end.js [P1,…,Pk] [SECONDS] [SEED]
//   e.g. node scripts/bci_2m_end_to_end.js 3,5,7 240 1
//   SECONDS is capped at 280; the time is checked between instances, so the last one may run past
//   the cut (at k >= 4 by up to about 30 s). Deterministic for a given seed up to the time cut.
//   With k >= 5 the running counts are printed after each instance.
'use strict';
const P=(process.argv[2]||'3,5,7').split(',').map(Number),SEC=Math.min(+(process.argv[3]||120),280);let seed=+process.argv[4]||1;
const rnd=()=>{seed=(seed+0x6d2b79f5)|0;let t=Math.imul(seed^(seed>>>15),1|seed);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296};
const ri=k=>Math.floor(rnd()*k),pick=a=>a[ri(a.length)],md=(x,m)=>((x%m)+m)%m;
const inv=(a,m)=>{a=md(a,m);if(m===1)return 0;for(let b=1;b<m;b++)if(a*b%m===1)return b;throw Error('inv')};
const k=P.length,Q=[2,...P],n=Q.reduce((a,b)=>a*b),V=2*n;
const NN=[1];for(const q of Q)NN.push(NN[NN.length-1]*q);// NN[i]=2m_{<i}
const E=Q.map(q=>{const o=n/q;return o*inv(o%q,q)%n});
const dig=Array.from({length:n},(_,x)=>Q.map(q=>x%q));
const enc=v=>{let s=0;for(let j=0;j<=k;j++)s+=v[j]*E[j];return s%n};
const comp=(a,b)=>{const r=new Int32Array(V);for(let x=0;x<V;x++)r[x]=a[b[x]];return r};
const invp=a=>{const r=new Int32Array(V);for(let x=0;x<V;x++)r[a[x]]=x;return r};
const id=()=>Int32Array.from({length:V},(_,x)=>x);
const pw=(c,e)=>{const r=new Int32Array(V),s=new Uint8Array(V);for(let x=0;x<V;x++)if(!s[x]){const cy=[];let y=x;while(!s[y]){s[y]=1;cy.push(y);y=c[y]}const L=cy.length,ee=md(e,L);for(let i=0;i<L;i++)r[cy[i]]=cy[(i+ee)%L]}return r};
const ord=c=>{const s=new Uint8Array(V);const g=(a,b)=>b?g(b,a%b):a;let o=1;for(let x=0;x<V;x++)if(!s[x]){let y=x,L=0;while(!s[y]){s[y]=1;y=c[y];L++}o=o/g(o,L)*L}return o};
const crt=(r1,m1,r2,m2)=>{// x=r1 mod m1, r2 mod m2 coprime
  if(m1===1)return md(r2,m2);const B=BigInt;let a=B(m1),m=B(m2);let[x0,x1,r0,rr]=[0n,1n,m,((a%m)+m)%m];while(rr){const q=r0/rr;[r0,rr]=[rr,r0-q*rr];[x0,x1]=[x1,x0-q*x1]}const iv=((x0%m)+m)%m;return Number((B(r1)+a*((((B(r2)-B(r1))*iv)%m+m)%m))%(a*m))};
const T=(()=>{const r=new Int32Array(V);for(let x=0;x<n;x++){r[x]=(x+1)%n;r[n+x]=n+(x+1)%n}return r})();
const tp=e=>{e=md(e,n);const r=new Int32Array(V);for(let x=0;x<n;x++){r[x]=(x+e)%n;r[n+x]=n+(x+e)%n}return r};
const Phi=(c,x)=>comp(tp(x),pw(c,-x));
const lpart=(g,l)=>{const o=ord(g);let a=1,b=o;while(b%l===0){b/=l;a*=l}return a===1?id():pw(g,crt(0,b,1%a,a))};
const gen=(p,d)=>{for(let g=1;g<p;g++){let x=g,o=1;while(x!==1){x=x*g%p;o++}if(o===d)return g}};
function rndElt(){
  // structured uniform pi (notes), pi' (blocks)
  const dep=[];const L=[];
  for(let l=1;l<=k;l++){const p=P[l-1];const divs=[];for(let d=1;d<=p-1;d++)if((p-1)%d===0)divs.push(d);
    const am=rnd()<.4?null:{cs:[0,...Array(l-1).keys()].map(j=>j).filter(()=>rnd()<.6),g:gen(p,pick(divs))};
    const bm=rnd()<.55?null:{cs:[...Array(l).keys()].filter(()=>rnd()<.35)};
    const same=rnd()<.8;const mk=()=>({a:new Map(),b:new Map(),w:Array.from({length:k+1},()=>ri(12)),z:Array.from({length:k+1},()=>ri(p))});
    const s1=mk();const s2=same?s1:mk();L.push({p,am,bm,s:[s1,s2],lin:rnd()<.5})}
  const mkp=side=>{const f=new Int32Array(n);for(let x=0;x<n;x++){const v=dig[x],w=v.slice();for(let l=1;l<=k;l++){const{p,am,bm,s,lin}=L[l-1],S=s[side];let a=1,b=0;
      if(am){const key=am.cs.map(j=>v[j]).join();if(!S.a.has(key)){let e=lin?am.cs.reduce((t,j)=>t+v[j]*S.w[j],0):ri(p-1),r=1;for(let i=0;i<e%(p-1);i++)r=r*am.g%p;S.a.set(key,r)}a=S.a.get(key)}
      if(bm){const key=bm.cs.map(j=>v[j]).join();if(!S.b.has(key))S.b.set(key,ri(p));b=S.b.get(key)}
      w[l]=(a*v[l]+b)%p}f[x]=enc(w)}return f};
  const a=mkp(0),b=mkp(1),c=new Int32Array(V);for(let x=0;x<n;x++){c[a[x]]=a[(x+1)%n];c[n+b[x]]=n+b[(x+1)%n]}return c}
function chord(c){const par=Int32Array.from({length:n},(_,x)=>x),F=a=>{while(par[a]!==a){par[a]=par[par[a]];a=par[a]}return a};
  const xs=n<=3000?[...Array(n).keys()]:Array.from({length:n>20000?120:400},()=>ri(n));
  for(const x of xs)for(let a=0;a<n;a++){const d=md(c[n+(x+a)%n]-n-c[x],n);const r=F(a),s=F(d);if(r!==s)par[r]=s}
  // optional closures row by row: make a parity / row constant or periodic at some level
  for(let j=1;j<=k;j++)if(rnd()<.6){const m=pick(NN.slice(1,j+1)),R=new Set();for(let d=0;d<m;d++)if(rnd()<.5)R.add(d);for(let a=0;a<n;a++)if(R.has(a%m)){const r=F(a),s=F((a+E[j])%n);if(r!==s)par[r]=s}}
  const out=[];
  for(let tr=0;tr<4;tr++){const de=pick([.15,.3,.5,.7]);const ch=new Map();const A=[];for(let a=0;a<n;a++){const r=F(a);if(!ch.has(r))ch.set(r,rnd()<de);if(ch.get(r))A.push(a)}
    const I=new Uint8Array(n);for(const a of A)I[a]=1;if(A.length&&A.length<n&&E.every(e=>A.some(a=>!I[(a+e)%n])))out.push({A,I})}
  return out}
const isAut=(g,{A,I})=>{const s=new Uint8Array(V);for(let x=0;x<V;x++){if((x<n)!==(g[x]<n)||s[g[x]])return false;s[g[x]]=1}
  for(let q=0;q<(n>20000?600:n);q++)for(const a of A){const x=n>20000?ri(n):q,y=(x+a)%n;if(!I[md(g[n+y]-n-g[x],n)])return false}return true};
const st={};const inc=(s,b=1)=>st[s]=(st[s]||0)+b;
class Fail extends Error{}
const need=(b,s)=>{if(!b)throw new Fail(s)};
function run(c0,W){let c=c0;const{A,I}=W;
  const S=Q.map((q,l)=>A.filter(a=>!I[(a+E[l])%n]));
  const mult=(g,l,x)=>{const o=x<n?0:n;return md(dig[g[o+(x-o+E[l])%n]-o][l]-dig[g[x]-o][l],Q[l])};
  const conj=(psi,why)=>{need(isAut(psi,W),'notaut '+why);c=comp(comp(psi,c),invp(psi))};
  const Hc=l=>{const N=[...new Set(S[l].map(a=>a%NN[l]))];need(N.length,'N*empty');let r=[];for(let j=0;j<l;j++)if(N.some(d=>(d-N[0])%Q[j]))r.push(j);return{N,co:r}};
  const all62=()=>{for(let l=2;l<=k;l++){const z=pw(c,NN[l]);const{N}=Hc(l);const rh=x=>{const o=x<n?0:n;return md(dig[z[x]-o][l]-dig[x-o][l],Q[l])};
     for(let t=0;t<60;t++){const x=ri(n),d=pick(N);need(rh(x)===rh(n+(x+d)%n)&&rh(x)!==0,'6.2 l='+l)}}};
  all62();
  const sz=i=>{const N=NN[i],p=Q[i];const e=crt(1%N,N,0,p),b=inv(N%p,p);// kappa=prod_x (t^{xe}c^{-xe})^b
    const te=crt(e%(N*p),N*p,0,n/(N*p));const ce=pw(c,te),tt=tp(te);let kap=id(),cur=id();const cinv=invp(ce);
    for(let x=0;x<N;x++){kap=comp(kap,pw(cur,b));cur=comp(comp(tt,cur),cinv)}
    conj(kap,'SZ'+i);const M=N*p,al=md(c[0],M),be=md(c[n]-n,M);for(let x=0;x<n;x++)need(md(c[x]-x,M)===al&&md(c[n+x]-n-x,M)===be,'notpair '+i);
    need(al===be,'alpha!=beta '+i);let u=inv(al,M);while(E.some((_,j)=>u%Q[j]===0))u+=M;c=pw(c,u)};
  // bottom
  { const m=[mult(c,1,0),mult(c,1,E[0])],mb=[mult(c,1,n),mult(c,1,n+E[0])],p=P[0];need(m[0]*m[1]%p===1&&mb[0]*mb[1]%p===1,'m0m1');
    const half=h=>({nc:S[1].some(a=>a%2===h),sees:Q.map((_,l)=>l>=2&&S[l].some(a=>a%2===h))});const hs=[half(0),half(1)];
    for(const h of[0,1])if(mb[h]!==m[0]){inc('mixed half');need(!hs[h].nc,'mixed not constant')}
    if(m[0]!==1||mb[0]!==1){need(m[0]!==1&&mb[0]!==1,'one trivial');
      const ncs=[0,1].filter(h=>hs[h].nc);need(ncs.length===1,'case c with m!=1');const nc=ncs[0],o=1-nc,Yl=hs[o].sees;
      const inM=x=>x<n?x%2===1:(x-n)%2===(1+nc)%2;let psi;
      if(!Yl.some(Boolean)){inc('case a');const D=comp(c,tp(-1));psi=id();for(let x=0;x<V;x++)if(inM(x))psi[x]=D[x]}
      else{inc('case b');let N=1;for(let j=1;j<k-1;j++)N*=P[j];const D=comp(pw(c,N),tp(-N));let e=1;const L0=[];for(let l=2;l<=k;l++)if(Yl[l]){if(hs[nc].sees[l]){e*=Q[l]}else L0.push(l)}
        if(e>1)inc('case b L1');const De=pw(D,e);const pm=id();for(let x=0;x<V;x++)if(inM(x)){const o2=x<n?0:n;let y=De[x]-o2;const v=dig[y].slice();for(const l of L0)v[l]=dig[x-o2][l];pm[x]=o2+enc(v)}
        psi=comp(pw(D,(1-e)/2),pm);let ord2=m[0]!==1;if(ord2)inc('b m='+m[0])}
      conj(invp(psi),'bottom')}
    for(const x of[0,E[0],n,n+E[0]])need(mult(c,1,x)===1,'mult1 bottom');sz(1)}
  // levels 2..k
  for(let i=2;i<=k;i++){const N=NN[i],p=Q[i],{N:Ns,co}=Hc(i),e0=Ns[0];
    const free=[];for(let j=0;j<i;j++)if(!co.includes(j))free.push(j);const cc=free.reduce((t,j)=>t*Q[j],1);
    const rho=()=>{const z=pw(c,N);return x=>{const o=x<n?0:n;return md(dig[z[x]-o][i]-dig[x-o][i],p)}};
    const lp=(z,l)=>{let a=1,b=p-1;while(b%l===0){b/=l;a*=l}const e=crt(0,b,1%a,a);let r=1;for(let j=0;j<e;j++)r=r*z%p;return r};
    const constl=l=>{const r=rho();const v=new Set();for(let x=0;x<N;x++){v.add(lp(r(x),l));v.add(lp(r(n+x),l))}return v.size===1};
    const primes=[];for(let q=2,r=p-1;r>1;q++)if(r%q===0){primes.push(q);while(r%q===0)r/=q}
    for(const l of primes){const j0=Q.indexOf(l);const active=j0>=0&&j0<i&&cc%l===0;let la=1;while((p-1)%(la*l)===0)la*=l;const lb=(p-1)/la;
      if(constl(l))inc('trivial l-part');else inc('nontrivial l-part');
      const xs=[];if(!active)for(let x=0;x<cc;x++)xs.push(x);else for(let x=0;x<cc;x+=l)xs.push(x);
      const b=crt(0,lb,inv(xs.length%la,la)%la,la);let pi=id();for(const x of xs)pi=comp(pi,Phi(c,x));conj(pw(pi,b),'Tr');
      if(!active){need(constl(l),'Tr a');continue}
      if(!constl(l))inc('LemmaQ active lvl'+i+' l='+l);
      const win=new Set(),bet=new Set();for(let q=i+1;q<=k;q++)for(const a of S[q])((a-e0)%l===0?win:bet).add(q);
      const keep=[];for(let q=i+1;q<=k;q++)if(bet.has(q)||!win.has(q))keep.push(q);
      if([...bet].some(q=>win.has(q)))inc('Lc nonempty');
      // F7 shape: row in N*_i with only trivial slices leaving the cluster
      const Nt=new Set();for(let q=i+1;q<=k;q++)for(const a of S[q])Nt.add(a%N);const nt=[...Nt];const f7=nt.length&&Ns.some(D=>!Nt.has(D)&&(()=>{for(let j=0;j<i;j++)if((D-nt[0])%Q[j]&&!nt.some(d=>(d-nt[0])%Q[j]))return true;return false})());
      if(f7){inc('N*_i-row between clusters (repaired F7)');if(!constl(l))inc('N*_i-row between clusters, Lemma Q active')}
      const psi=id();for(let r=1;r<l;r++){const xi=lpart(Phi(c,r*E[j0]%n),l);for(let x=0;x<V;x++){const o=x<n?0:n;const rr=md((x-o)-(o?e0:0),l);if(rr!==r)continue;const v=dig[xi[x]-o].slice(),w=dig[x-o];for(const q of keep){if(win.has(q)&&v[q]!==w[q])need(0,'xi moves Lc');v[q]=w[q]}psi[x]=o+enc(v)}}
      conj(psi,'Q');need(constl(l),'Q const')}
    all62();sz(i)}
  for(let x=0;x<V;x++)need(c[x]===T[x],'final');inc('OK k='+k);if(k>=5)console.log(JSON.stringify(st))}
const t0=Date.now();let inst=0;const fails={};
while(Date.now()-t0<SEC*1000){const c=rndElt();for(const W of chord(c)){if(Date.now()-t0>SEC*1000)break;if(!isAut(c,W)){inc('skip');continue}inst++;try{run(c,W)}catch(e){if(!(e instanceof Fail))throw e;fails[e.message]=(fails[e.message]||0)+1}}}
console.log(P.join(),'seed',+process.argv[4]||1,'instances',inst,'fails',JSON.stringify(fails),'secs',Math.round((Date.now()-t0)/1000));console.log(JSON.stringify(st));
