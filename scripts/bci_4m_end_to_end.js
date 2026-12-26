// End-to-end run of the level step for n = 4m, m = P1·…·Pk odd squarefree, with Z_4 as the first
// (coarsest) level (notes/problems/bci-4m.md, sections 3 and 4; read-only: nothing here is used by a
// proof). Adapted from scripts/bci_2m_end_to_end.js; what differs:
//   - coordinates Z_4 × Z_P1 × … × Z_Pk (Chinese remainders), Z_4 first;
//   - c' = (π, π') t (π, π')^{-1} with π, π' uniform: at level 0 the map y ↦ e y + b (e = ±1, the same e
//     on notes and blocks, so that c' acts on the classes mod 4 by one translation r on both sides:
//     the conclusion of Lemma M is assumed, not tested), at the odd levels as in the 2m script;
//   - level 0: c' is replaced by the power c'^u, u ≡ r^{-1} (mod 4), u ≡ 1 (mod m);
//   - at each odd level i the group H_i has a Z_4-part 0, 2Z_4 or Z_4 (index h4 = 4, 2, 1), and the
//     index c of H_i is h4 times the odd primes before i not in H_i;
//   - for the prime ℓ = 2 of p_i − 1 with h4 > 1: Lemma Tr (b') (an average over the multiples of h4 below
//     c, an odd number of them), then Lemma Q in two stages: stage 1 (only when h4 = 4) with ξ the 2-part
//     of Φ_{2E_0} on the pieces whose Z_4-coordinate is 2 or 3, "within" rows those with Z_4-difference 0;
//     stage 2 with ξ the 2-part of Φ_{E_0} on the pieces of odd Z_4-coordinate, "within" rows those with
//     even Z_4-difference. Odd ℓ as in the 2m script (Lemma Tr (a) or (b), Lemma Q with pieces by Z_ℓ);
//   - 6.2*_l at every odd level (sampled), at the start and after each class step;
//   - equal translations at level i by κ = ∏_x (t^{xe} c'^{−xe})^b, b·M_i ≡ 1 (mod p_i).
// Every conjugator is checked to be a web automorphism (all edges up to 20000 notes), the class step to
// make ρ constant, and at the end c' = t at every point.
// Limits: c' is a conjugate of t by construction, so a solution exists; the dihedral chain, the Sylow
// normalisations and Lemma M are not run.
// usage: node scripts/bci_4m_end_to_end.js [P1,…,Pk] [SECONDS] [SEED]
//   e.g. node scripts/bci_4m_end_to_end.js 3,5 60 1     (n = 60; the first argument is the odd primes, not n)
//   SECONDS is capped at 280; checked between instances.
//   Controls (environment CONTROL): 'nostage1' skips stage 1 of Lemma Q when H_i meets Z_4 in 0;
//   'onestage' replaces both stages by the Lemma Q of the 2m case with pieces indexed by Z_4 and
//   x_r = r·E_0. Both are expected to fail on some instances.
'use strict';
const P=(process.argv[2]||'3,5').split(',').map(Number),SEC=Math.min(+(process.argv[3]||120),280);let seed=+process.argv[4]||1;
const rnd=()=>{seed=(seed+0x6d2b79f5)|0;let t=Math.imul(seed^(seed>>>15),1|seed);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296};
const ri=k=>Math.floor(rnd()*k),pick=a=>a[ri(a.length)],md=(x,m)=>((x%m)+m)%m;
const gcd=(a,b)=>b?gcd(b,a%b):a;
const inv=(a,m)=>{a=md(a,m);if(m===1)return 0;for(let b=1;b<m;b++)if(a*b%m===1)return b;throw Error('inv')};
const k=P.length,Q=[4,...P],n=Q.reduce((a,b)=>a*b),V=2*n;
const NN=[1];for(const q of Q)NN.push(NN[NN.length-1]*q);// NN[i] = M_i, the number of i-fibres of a side
const E=Q.map(q=>{const o=n/q;return o*inv(o%q,q)%n});
const dig=Array.from({length:n},(_,x)=>Q.map(q=>x%q));
const enc=v=>{let s=0;for(let j=0;j<=k;j++)s+=v[j]*E[j];return s%n};
const comp=(a,b)=>{const r=new Int32Array(V);for(let x=0;x<V;x++)r[x]=a[b[x]];return r};
const invp=a=>{const r=new Int32Array(V);for(let x=0;x<V;x++)r[a[x]]=x;return r};
const id=()=>Int32Array.from({length:V},(_,x)=>x);
const pw=(c,e)=>{const r=new Int32Array(V),s=new Uint8Array(V);for(let x=0;x<V;x++)if(!s[x]){const cy=[];let y=x;while(!s[y]){s[y]=1;cy.push(y);y=c[y]}const L=cy.length,ee=md(e,L);for(let i=0;i<L;i++)r[cy[i]]=cy[(i+ee)%L]}return r};
const ord=c=>{const s=new Uint8Array(V);let o=1;for(let x=0;x<V;x++)if(!s[x]){let y=x,L=0;while(!s[y]){s[y]=1;y=c[y];L++}o=o/gcd(o,L)*L}return o};
const crt=(r1,m1,r2,m2)=>{if(m1===1)return md(r2,m2);const B=BigInt;let a=B(m1),m=B(m2);let[x0,x1,r0,rr]=[0n,1n,m,((a%m)+m)%m];while(rr){const q=r0/rr;[r0,rr]=[rr,r0-q*rr];[x0,x1]=[x1,x0-q*x1]}const iv=((x0%m)+m)%m;return Number((B(r1)+a*((((B(r2)-B(r1))*iv)%m+m)%m))%(a*m))};
const T=(()=>{const r=new Int32Array(V);for(let x=0;x<n;x++){r[x]=(x+1)%n;r[n+x]=n+(x+1)%n}return r})();
const tp=e=>{e=md(e,n);const r=new Int32Array(V);for(let x=0;x<n;x++){r[x]=(x+e)%n;r[n+x]=n+(x+e)%n}return r};
const Phi=(c,x)=>comp(tp(x),pw(c,-x));
const lpart=(g,l)=>{const o=ord(g);let a=1,b=o;while(b%l===0){b/=l;a*=l}return a===1?id():pw(g,crt(0,b,1%a,a))};
const gen=(p,d)=>{for(let g=1;g<p;g++){let x=g,o=1;while(x!==1){x=x*g%p;o++}if(o===d)return g}};
function rndElt(){
  const e0=rnd()<.5?1:3;const L=[];
  for(let l=1;l<=k;l++){const p=P[l-1];const divs=[];for(let d=1;d<=p-1;d++)if((p-1)%d===0)divs.push(d);
    const am=rnd()<.4?null:{cs:[...Array(l).keys()].filter(()=>rnd()<.6),g:gen(p,pick(divs))};
    const bm=rnd()<.55?null:{cs:[...Array(l).keys()].filter(()=>rnd()<.35)};
    const same=rnd()<.8;const mk=()=>({a:new Map(),b:new Map(),w:Array.from({length:k+1},()=>ri(12))});
    const s1=mk();const s2=same?s1:mk();L.push({p,am,bm,s:[s1,s2],lin:rnd()<.5})}
  const b0=[ri(4),ri(4)];
  const mkp=side=>{const f=new Int32Array(n);for(let x=0;x<n;x++){const v=dig[x],w=v.slice();w[0]=md(e0*v[0]+b0[side],4);for(let l=1;l<=k;l++){const{p,am,bm,s,lin}=L[l-1],S=s[side];let a=1,b=0;
      if(am){const key=am.cs.map(j=>v[j]).join();if(!S.a.has(key)){let e=lin?am.cs.reduce((t,j)=>t+v[j]*S.w[j],0):ri(p-1),r=1;for(let i=0;i<e%(p-1);i++)r=r*am.g%p;S.a.set(key,r)}a=S.a.get(key)}
      if(bm){const key=bm.cs.map(j=>v[j]).join();if(!S.b.has(key))S.b.set(key,ri(p));b=S.b.get(key)}
      w[l]=(a*v[l]+b)%p}f[x]=enc(w)}return f};
  const a=mkp(0),b=mkp(1),c=new Int32Array(V);for(let x=0;x<n;x++){c[a[x]]=a[(x+1)%n];c[n+b[x]]=n+b[(x+1)%n]}return c}
function chord(c){const par=Int32Array.from({length:n},(_,x)=>x),F=a=>{while(par[a]!==a){par[a]=par[par[a]];a=par[a]}return a};
  const xs=n<=3000?[...Array(n).keys()]:Array.from({length:n>20000?120:400},()=>ri(n));
  for(const x of xs)for(let a=0;a<n;a++){const d=md(c[n+(x+a)%n]-n-c[x],n);const r=F(a),s=F(d);if(r!==s)par[r]=s}
  for(let j=1;j<=k;j++)if(rnd()<.6){const m=pick(NN.slice(1,j+1)),R=new Set();for(let d=0;d<m;d++)if(rnd()<.5)R.add(d);for(let a=0;a<n;a++)if(R.has(a%m)){const r=F(a),s=F((a+E[j])%n);if(r!==s)par[r]=s}}
  const out=[];
  for(let tr=0;tr<4;tr++){const de=pick([.15,.3,.5,.7]);const ch=new Map();const A=[];for(let a=0;a<n;a++){const r=F(a);if(!ch.has(r))ch.set(r,rnd()<de);if(ch.get(r))A.push(a)}
    const I=new Uint8Array(n);for(const a of A)I[a]=1;
    // aperiodic: not kept by the elements of order 2 and p_j (E_j is (1 at j, 0 elsewhere); 2m = (2, 0, …))
    const pers=[2*E[0]%n,...E.slice(1)];
    if(A.length&&A.length<n&&pers.every(e=>A.some(a=>!I[(a+e)%n])))out.push({A,I})}
  return out}
const isAut=(g,{A,I})=>{const s=new Uint8Array(V);for(let x=0;x<V;x++){if((x<n)!==(g[x]<n)||s[g[x]])return false;s[g[x]]=1}
  for(let q=0;q<(n>20000?600:n);q++)for(const a of A){const x=n>20000?ri(n):q,y=(x+a)%n;if(!I[md(g[n+y]-n-g[x],n)])return false}return true};
const st={};const inc=(s,b=1)=>st[s]=(st[s]||0)+b;
class Fail extends Error{}
const need=(b,s)=>{if(!b)throw new Fail(s)};
function run(c0,W){let c=c0;const{A,I}=W;
  const S=Q.map((q,l)=>A.filter(a=>!I[(a+E[l])%n]));// elements of A whose row at level l is not constant
  const conj=(psi,why)=>{need(isAut(psi,W),'notaut '+why);c=comp(comp(psi,c),invp(psi))};
  const Hc=l=>{const N=[...new Set(S[l].map(a=>a%NN[l]))];need(N.length,'N*empty');let g4=4;for(const d of N)g4=gcd(g4,md(d-N[0],4));
    const free=[];for(let j=1;j<l;j++)if(!N.some(d=>(d-N[0])%Q[j]))free.push(j);return{N,h4:g4,free}};
  const all62=()=>{for(let l=1;l<=k;l++){const z=pw(c,NN[l]);const{N}=Hc(l);const rh=x=>{const o=x<n?0:n;return md(dig[z[x]-o][l]-dig[x-o][l],Q[l])};
     for(let t=0;t<60;t++){const x=ri(n),d=pick(N);need(rh(x)===rh(n+(x+d)%n)&&rh(x)!==0,'6.2 l='+l)}}};
  // level 0: the classes mod 4
  const r=md(c[0],4),rb=md(c[n]-n,4);for(let x=0;x<n;x++)need(md(c[x]-x,4)===r&&md(c[n+x]-n-x,4)===rb,'level 0 not a pair of translations');
  need(r===rb,'mixed (Lemma M case, not built here)');
  {let u=crt(inv(r,4),4,1,n/4);c=pw(c,u)}
  all62();
  const sz=i=>{const N=NN[i],p=Q[i];const e=crt(1%N,N,0,p),b=inv(N%p,p);
    const te=crt(e%(N*p),N*p,0,n/(N*p));const ce=pw(c,te),tt=tp(te);let kap=id(),cur=id();const cinv=invp(ce);
    for(let x=0;x<N;x++){kap=comp(kap,pw(cur,b));cur=comp(comp(tt,cur),cinv)}
    conj(kap,'SZ'+i);const M=N*p,al=md(c[0],M),be=md(c[n]-n,M);for(let x=0;x<n;x++)need(md(c[x]-x,M)===al&&md(c[n+x]-n-x,M)===be,'notpair '+i);
    need(al===be,'alpha!=beta '+i);let u=inv(al,M);while(gcd(u,n)!==1)u+=M;c=pw(c,u)};
  for(let i=1;i<=k;i++){const N=NN[i],p=Q[i],{N:Ns,h4,free}=Hc(i),e0=Ns[0];
    const cc=h4*free.reduce((t,j)=>t*Q[j],1);inc('h4='+h4);
    const rho=()=>{const z=pw(c,N);return x=>{const o=x<n?0:n;return md(dig[z[x]-o][i]-dig[x-o][i],p)}};
    const lp=(z,l)=>{let a=1,b=p-1;while(b%l===0){b/=l;a*=l}const e=crt(0,b,1%a,a);let r=1;for(let j=0;j<e;j++)r=r*z%p;return r};
    // value set of the l-part of rho, as a function of a key of the position
    const lvals=(l,keyf)=>{const rr=rho();const mp=new Map();let ok=true;for(let x=0;x<N;x++){for(const [y,kk] of [[x,keyf(x,0)],[n+x,keyf(x,1)]]){const v=lp(rr(y),l);if(mp.has(kk)&&mp.get(kk)!==v)ok=false;mp.set(kk,v)}}return{ok,size:new Set(mp.values()).size}};
    const constl=l=>lvals(l,()=>0).ok;
    const primes=[];for(let q=2,rr=p-1;rr>1;q++)if(rr%q===0){primes.push(q);while(rr%q===0)rr/=q}
    // Lemma Q with pieces given by pieceOf(position residue) and the element x_r for each piece
    const lemmaQ=(l,pieceOf,xOf,sameRow,tag)=>{
      const win=new Set(),bet=new Set();for(let q=i+1;q<=k;q++)for(const a of S[q])(sameRow(md(a-e0,n))?win:bet).add(q);
      const keep=[];for(let q=i+1;q<=k;q++)if(bet.has(q)||!win.has(q))keep.push(q);
      if([...bet].some(q=>win.has(q)))inc('Lc nonempty '+tag);
      const xis=new Map();const psi=id();
      for(let x=0;x<V;x++){const o=x<n?0:n;const pos=o?md(x-o-e0,n):x;const pc=pieceOf(pos);const xr=xOf(pc);if(xr===0)continue;
        if(!xis.has(xr))xis.set(xr,lpart(Phi(c,xr),l));const xi=xis.get(xr);const v=dig[xi[x]-o].slice(),w=dig[x-o];
        for(const q of keep){if(win.has(q)&&v[q]!==w[q])need(0,'xi moves Lc '+tag);v[q]=w[q]}psi[x]=o+enc(v)}
      conj(psi,'Q '+tag)};
    for(const l of primes){
      let la=1;while((p-1)%(la*l)===0)la*=l;const lb=(p-1)/la;
      {const rr=rho();const vs=new Set();for(let x=0;x<N;x++){vs.add(rr(x));vs.add(rr(n+x))}inc("rho values "+vs.size)}if(constl(l))inc("trivial l-part");else inc("nontrivial l-part");
      if(l===2){
        const xs=[];for(let x=0;x<cc;x+=h4)xs.push(x);// Lemma Tr (a) when h4 = 1, (b') otherwise
        const b=crt(0,lb,inv(xs.length%la,la)%la,la);let pi=id();for(const x of xs)pi=comp(pi,Phi(c,x));conj(pw(pi,b),'Tr2');
        if(h4===1){need(constl(2),'Tr a, l=2');continue}
        need(lvals(2,(x,side)=>md((side?x-e0:x),h4)).ok,'Tr b\' l=2: not a function of the Z_4-coordinate');
        if(!constl(2))inc('Lemma Q active, l=2, h4='+h4);
        if(h4===4&&process.env.CONTROL==='onestage'){lemmaQ(2,pos=>md(pos,4),pc=>pc*E[0]%n,d=>md(d,4)===0,'onestage');need(constl(2),'Q const l=2 (one stage)');continue}
        if(h4===4&&process.env.CONTROL!=='nostage1'){lemmaQ(2,pos=>md(pos,4)>=2?1:0,pc=>pc?2*E[0]%n:0,d=>md(d,4)===0,'stage1');
          need(lvals(2,(x,side)=>md((side?x-e0:x),2)).ok,'stage 1 does not leave a function of the parity');inc('stage 1 run')}
        lemmaQ(2,pos=>md(pos,2),pc=>pc?E[0]:0,d=>md(d,2)===0,'stage2');need(constl(2),'Q const l=2');inc('stage 2 run, h4='+h4);continue}
      const j0=Q.indexOf(l);const active=j0>=1&&j0<i&&free.includes(j0);
      const xs=[];if(!active)for(let x=0;x<cc;x++)xs.push(x);else for(let x=0;x<cc;x+=l)xs.push(x);
      const b=crt(0,lb,inv(xs.length%la,la)%la,la);let pi=id();for(const x of xs)pi=comp(pi,Phi(c,x));conj(pw(pi,b),'Tr');
      if(!active){need(constl(l),'Tr a');continue}
      if(!constl(l))inc('Lemma Q active, odd l');
      lemmaQ(l,pos=>md(pos,l),pc=>pc?pc*E[j0]%n:0,d=>md(d,l)===0,'odd');need(constl(l),'Q const odd l')}
    all62();sz(i)}
  for(let x=0;x<V;x++)need(c[x]===T[x],'final');inc('OK')}
const t0=Date.now();let inst=0;const fails={};
while(Date.now()-t0<SEC*1000){const c=rndElt();for(const W of chord(c)){if(Date.now()-t0>SEC*1000)break;if(!isAut(c,W)){inc('skip');continue}inst++;try{run(c,W)}catch(e){if(!(e instanceof Fail))throw e;fails[e.message]=(fails[e.message]||0)+1}}}
console.log('n',n,'=',Q.join('·'),'seed',+process.argv[4]||1,'instances',inst,'fails',JSON.stringify(fails),'secs',Math.round((Date.now()-t0)/1000));console.log(JSON.stringify(st));
