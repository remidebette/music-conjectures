// Costs that see the rhythm, for two grammars, on the experts' trees of the Jazz Harmony Treebank.
// A test bench, not certified.
// node scripts/jht_rhythm.js <harmtrace|rohrmeier|none> <rules> <lines> <metre>
// rules: of HarmTraceDump.lean or GrammarDump.lean ('-' for none, where any two spans join);
// lines: of jht_convert.py --key-from-head; metre: of jht_metre.py.
//
// The rule costs are those of jht_harmtrace_fit.js and jht_explore.py at their best: the share of a
// kind of rule among the rules of the same symbol (HarmTrace) or class of symbol (Rohrmeier), in
// the same place under the rule above. The rhythm cost is paid where a span is split in two: the
// chord that starts the second part has a metrical strength, and the cost is -log2 of how often the
// experts split at such a chord when they could. Three ways to say "such a chord":
//   gap     how far its strength is below the strongest chord the span could be split at
//   pair    its strength and the strongest one
//   start   the gap, and whether it is stronger or weaker than the first chord of the span
// Five folds (tune number mod 5). The extra price of a skip, the way and the weight of the rhythm
// are chosen inside the training tunes.
const fs=require('fs');
const [,, which,rulesFile,linesFile,metreFile]=process.argv;
const lines=f=>fs.readFileSync(f,'utf8').split(/\r?\n/).filter(l=>l.trim());
let raw,hang=false;
if(which==='harmtrace'){hang=true; raw=lines(rulesFile).filter(l=>l.includes('|')).map(l=>{const [x,k,o]=l.split('|'); return {x,k,c:x,o:o.split(' ')};});}
else if(which==='rohrmeier') raw=lines(rulesFile).filter(l=>/^\d+\|/.test(l)).map(l=>{const [x,c,k,o]=l.split('|'); return {x:'n'+x,k,c,flag:k==='0',o:o.split(' ').map(s=>s[0]==='t'?'t:'+s.slice(1):s)};});
else{raw=[{x:'x',k:'join',c:'',o:['x','x']}]; const q=['maj','min','dom7','min7','maj7','dim','hdim','dim7','sus4','sus2','six','add9','dom7sus4']; for(let r=0;r<12;r++) for(const a of q) raw.push({x:'x',k:'chord',c:'',o:[`t:${r}:${a}`]});}
const id=new Map(),names=[]; const sid=s=>{let i=id.get(s); if(i===undefined){i=names.length;id.set(s,i);names.push(s);} return i;};
const SK=hang?sid('skip'):-1;
const base=[...new Set(raw.map(r=>r.x))], PL=which==='none'?['U']:['U','L','M','R','L+','R+','U+'];
const at=(s,c)=>which==='none'?s:s+'@'+c;
for(const s of base) for(const c of PL) sid(at(s,c));
const NS=names.length, rules=[],un=[],bin=[],tern=[],tbin=[],lex=new Map();
for(let i=0;i<NS;i++){un.push([]);bin.push([]);tern.push([]);tbin.push([]);}
const add=(x,k,ctx,items,skip)=>{const r={x:sid(x),k,ctx,n:rules.length}; rules.push(r); const t=items.map(s=>s.startsWith('t:'));
  if(items.length===1&&t[0]){const c=items[0].slice(2); if(!lex.has(c)) lex.set(c,[]); lex.get(c).push(r); return;}
  const a=r.a=items.map((s,i)=>t[i]?s.slice(2):sid(s));
  if(a.length===1) un[a[0]].push(r); else if(a.length===2&&t[0]) tbin[a[1]].push(r); else if(a.length===2) bin[a[1]].push(r); else tern[a[2]].push(r);};
const cond=new Map(raw.map(r=>[r.x,r.c]));
for(const c of PL){for(const r of raw){const f=r.flag?'+':'',n=r.o.length;
    add(at(r.x,c),r.k,r.c+'@'+c,r.o.map((s,i)=>s.startsWith('t:')?s:at(s,n===1?'U'+f:i===0?'L'+f:i===n-1?'R'+f:'M')));}
  if(hang) for(const x of base){add(at(x,c),'hangLeft',cond.get(x)+'@'+c,['skip',at(x,'R+')]);add(at(x,c),'hangRight',cond.get(x)+'@'+c,[at(x,'L+'),'skip']);}}
if(names.length!==NS) throw new Error('unknown symbol '+names.slice(NS,NS+3));
const SKIPRULE=hang?{x:SK,k:'skip',ctx:'skip',n:rules.length}:null; if(hang) rules.push(SKIPRULE);
const metre=new Map(lines(metreFile).map(l=>{const [i,s]=l.split('|'); return [+i,s.split(' ').map(Number)];}));
const tunes=lines(linesFile).map(l=>{const [i,k,cs,sp]=l.trim().split('|'); const [t,m]=k.split(' ').map(Number);
  const w=cs.split(' ').map(c=>{const [p,q]=c.split(':');return ((+p-t+12)%12)+':'+q;}), s=metre.get(+i);
  if(s.length!==w.length) throw new Error('metre of tune '+i);
  return {id:+i,m,w,s,gold:new Set((sp||'').split(' ').filter(x=>x))};});
// the start symbol: the rule table is in the key of C (Rohrmeier: the degree I of C or C minor)
const startName={harmtrace:m=>`c:piece:0:${m}`,none:()=>'x',rohrmeier:m=>{const want=m?process.env.START_MINOR:process.env.START_MAJOR; return 'n'+want;}}[which];
for(const t of tunes) t.start=id.get(at(startName(t.m),'U'));
const ways={gap:(sk,M,si)=>''+(M-sk),pair:(sk,M,si)=>M+':'+sk,start:(sk,M,si)=>(M-sk)+':'+Math.sign(sk-si)};
function rhythm(ts,way){ // counts of chosen and possible splits in the experts' trees
  const yes=new Map(),all=new Map(); for(const t of ts) for(const g of t.gold){const [i,j]=g.split(',').map(Number); if(j-i<3) continue;
    let M=0; for(let k=i+1;k<j;k++) M=Math.max(M,t.s[k]);
    for(let k=i+1;k<j;k++){const f=way(t.s[k],M,t.s[i]); all.set(f,(all.get(f)||0)+1);
      if((k===i+1||t.gold.has(i+','+k))&&(k===j-1||t.gold.has(k+','+j))) yes.set(f,(yes.get(f)||0)+1);}}
  return {way,cost:f=>Math.log2((all.get(f)||0)+2)-Math.log2((yes.get(f)||0)+1)};}
function parse(tune,C,bad,R,lam){
  const w=tune.w,L=w.length,W=L+1,cost=new Float64Array(W*W*NS).fill(Infinity),back=new Array(W*W*NS),ent=new Array(W*W);
  const close=(i,j)=>{const b=(i*W+j)*NS,q=[]; for(let s=0;s<NS;s++) if(cost[b+s]<Infinity) q.push(s);
    while(q.length){const a=q.pop(); for(const r of un[a]){const c=cost[b+a]+C[r.n]; if(c<cost[b+r.x]-1e-9){cost[b+r.x]=c;back[b+r.x]=[r,b+a];q.push(r.x);}}}
    const e=[]; for(let s=0;s<NS;s++) if(cost[b+s]<Infinity) e.push(s); ent[i*W+j]=e;};
  for(let i=0;i<L;i++){const b=(i*W+i+1)*NS; for(const r of [...(lex.get(w[i])||[]),...(hang?[SKIPRULE]:[])]) if(C[r.n]<cost[b+r.x]){cost[b+r.x]=C[r.n];back[b+r.x]=[r];} close(i,i+1);}
  const sp=new Float64Array(W);
  for(let len=2;len<=L;len++) for(let i=0;i+len<=L;i++){const j=i+len,b=(i*W+j)*NS,p=bad&&!tune.gold.has(i+','+j)?bad:0;
    sp.fill(0); if(R&&len>2){let M=0; for(let k=i+1;k<j;k++) M=Math.max(M,tune.s[k]); for(let k=i+1;k<j;k++) sp[k]=lam*R.cost(R.way(tune.s[k],M,tune.s[i]));}
    const relax=(r,c,kids)=>{if(c<cost[b+r.x]-1e-9){cost[b+r.x]=c;back[b+r.x]=[r,...kids];}};
    {const rb=((i+1)*W+j)*NS; for(const B of ent[(i+1)*W+j]) for(const r of tbin[B]) if(r.a[0]===w[i]) relax(r,cost[rb+B]+C[r.n]+p+sp[i+1],[rb+B]);}
    for(let k=i+1;k<j;k++){const lb=(i*W+k)*NS,rb=(k*W+j)*NS,pk=p+sp[k];
      for(const B of ent[k*W+j]){const cb=cost[rb+B]+pk;
        for(const r of bin[B]){const ca=cost[lb+r.a[0]]; if(ca<Infinity) relax(r,ca+cb+C[r.n],[lb+r.a[0],rb+B]);}
        for(const r of tern[B]) for(let h=i+1;h<k;h++){const x=(i*W+h)*NS+r.a[0],y=(h*W+k)*NS+r.a[1],c=cost[x]+cost[y]; if(c<Infinity) relax(r,c+cb+sp[h]+C[r.n],[x,y,rb+B]);}}}
    close(i,j);}
  const root=L*NS+tune.start; if(!(cost[root]<Infinity)) return null;
  const used=[],spans=new Set(),st=[root]; while(st.length){const v=st.pop(),[r,...k]=back[v]; used.push(r); const c=Math.floor(v/NS),i=Math.floor(c/W),j=c%W; if(j-i>=2) spans.add(i+','+j); st.push(...k);}
  return {used,spans};}
const score=(ts,C,R,lam,bad=0,keep)=>{let h=0,n=0,s=0,m=0; for(const t of ts){const p=parse(t,C,bad,R,lam); if(!p){m++;continue;} if(keep) keep.set(t,p.used); for(const x of p.spans){n++; if(t.gold.has(x)) h++;} s+=p.used.filter(r=>r.k==='skip').length;} return [h,n,s,m];};
const flat=Float64Array.from(rules,r=>r.k==='skip'?10:1), kinds=new Map();
for(const r of rules){if(!kinds.has(r.ctx)) kinds.set(r.ctx,new Set()); kinds.get(r.ctx).add(r.k);}
const oracle=new Map();
function fit(ts,extra){const cnt=new Map(),tot=new Map();
  for(const t of ts) for(const r of oracle.get(t)||[]){const k=r.ctx+'|'+r.k; cnt.set(k,(cnt.get(k)||0)+1); tot.set(r.ctx,(tot.get(r.ctx)||0)+1);}
  return Float64Array.from(rules,r=>Math.log2((tot.get(r.ctx)||0)+kinds.get(r.ctx).size)-Math.log2((cnt.get(r.ctx+'|'+r.k)||0)+1)+(r.k==='skip'?extra:0));}
const pc=a=>`${a[0]} of ${a[1]} (${(100*a[0]/a[1]).toFixed(1)}%), ${a[2]} skipped, ${a[3]} not read`;
const r1=a=>(100*a[0]/a[1]).toFixed(1), sumUp=as=>as.reduce((p,q)=>p.map((v,i)=>v+q[i]));
const prec=a=>a[0]/a[1];
console.log(which,'| training trees:',pc(score(tunes,flat,null,0,20,oracle)));
const A=[],B=[],pick=[];
for(let f=0;f<5;f++){const tr=tunes.filter(t=>t.id%5!==f),te=tunes.filter(t=>t.id%5===f),inn=(f+1)%5,a=tr.filter(t=>t.id%5!==inn),b=tr.filter(t=>t.id%5===inn);
  let bx=0,bv=-1; if(hang) for(const x of [4,8,12,16]){const v=prec(score(b,fit(a,x),null,0)); if(v>bv){bv=v;bx=x;}}
  const Ca=fit(a,bx); let bw=null,bl=0; bv=-1;
  for(const [n,way] of Object.entries(ways)){const R=rhythm(a,way); for(const l of [0.5,1,2,4]){const v=prec(score(b,Ca,R,l)); if(v>bv){bv=v;bw=n;bl=l;}}}
  const Ct=fit(tr,bx); A.push(score(te,Ct,null,0)); B.push(score(te,Ct,rhythm(tr,ways[bw]),bl)); pick.push(`${bw}x${bl}`+(hang?`/${bx}`:''));
  console.log(`fold ${f}: ${r1(A[f])} without rhythm, ${r1(B[f])} with (${pick[f]})`);}
console.log(which,'| fitted, without rhythm:',pc(sumUp(A)));
console.log(which,'| fitted, with rhythm:',pc(sumUp(B)));
