// Fits costs for HarmTrace's grammar with skipped chords (Grammar/GrammarSkip.lean) on the experts'
// trees of the Jazz Harmony Treebank, and tests them by five folds. A test bench, not certified.
// Usage: node scripts/jht_harmtrace_fit.js <rules of HarmTraceDump.lean> <lines of jht_convert.py>
// Few of the experts' trees are trees of the grammar, so a training tune gives the tree of the
// grammar that is cheapest with a price per span that is not the experts', one per rule, ten per
// skip. CTX=1 lets a rule's cost also depend on the place of its symbol under the rule above.
const fs=require('fs');
const [,, rulesFile, linesFile]=process.argv;
const raw=fs.readFileSync(rulesFile,'utf8').split(/\r?\n/).filter(l=>l.includes('|')).map(l=>{const [x,k,o]=l.split('|');return {x,k,o:o.split(' ')};});
const id=new Map(), names=[]; const sid=s=>{let i=id.get(s); if(i===undefined){i=names.length;id.set(s,i);names.push(s);} return i;};
const SK=sid('skip'); for(const r of raw) sid(r.x);
const rules=[], un=[], bin=[], tern=[], tbin=[], lex=new Map();
const add=(x,k,items)=>{const n=rules.length; const r={x,k,n}; rules.push(r); const t=items.map(s=>s.startsWith('t:'));
  if(items.length===1&&t[0]){const c=items[0].slice(2); if(!lex.has(c)) lex.set(c,[]); lex.get(c).push(r);}
  else{const a=items.map((s,i)=>t[i]?s.slice(2):sid(s)); r.a=a;
    if(items.length===1) un[a[0]].push(r); else if(items.length===2&&t[0]) tbin[a[1]].push(r);
    else if(items.length===2) bin[a[1]].push(r); else tern[a[2]].push(r);}};
// with CTX=1 every symbol is split by its place under the rule above: only child (or top), left,
// middle or right, and whether that rule only hangs a skipped chord
const CTX=process.env.CTX==='1', places=CTX?['U','L','M','R','Lh','Rh']:[''], at=(s,c)=>CTX?s+'@'+c:s;
const base=[...names].filter(s=>s!=='skip'); names.length=1; id.clear(); id.set('skip',0);
for(const s of base) for(const c of places) sid(at(s,c));
un.length=bin.length=tern.length=tbin.length=0;
for(let i=0;i<names.length;i++){un.push([]);bin.push([]);tern.push([]);tbin.push([]);}
const put=(o)=>o.map((s,i)=>s.startsWith('t:')?s:at(s,o.length===1?'U':i===0?'L':i===o.length-1?'R':'M'));
for(const c of places){ for(const r of raw) add(id.get(at(r.x,c)),r.k,put(r.o));
  for(const x of base){const X=id.get(at(x,c)); add(X,'hangLeft',['skip',at(x,'Rh')]);add(X,'hangRight',[at(x,'Lh'),'skip']);}}
const NS=names.length;
const SKIPRULE={x:SK,k:'skip',n:rules.length}; rules.push(SKIPRULE);
const tunes=fs.readFileSync(linesFile,'utf8').split(/\r?\n/).filter(l=>l.trim()).map(l=>{const [i,k,cs,sp]=l.trim().split('|'); const [t,m]=k.split(' ').map(Number);
  return {id:+i,start:id.get(at(`c:piece:0:${m}`,'U')),w:cs.split(' ').map(c=>{const [p,q]=c.split(':');return (((+p)-t+12)%12)+':'+q;}),gold:new Set((sp||'').split(' ').filter(s=>s))};});
// the cheapest tree under rule costs `C` and a cost `bad` for a span of two or more not in gold
function parse(tune,C,bad){
  const w=tune.w,L=w.length,W=L+1,cost=new Float64Array(W*W*NS).fill(Infinity),back=new Array(W*W*NS),ent=new Array(W*W);
  const close=(i,j)=>{const b=(i*W+j)*NS; const q=[]; for(let s=0;s<NS;s++) if(cost[b+s]<Infinity) q.push(s);
    while(q.length){const a=q.pop(); for(const r of un[a]){const c=cost[b+a]+C[r.n]; if(c<cost[b+r.x]-1e-9){cost[b+r.x]=c;back[b+r.x]=[r,b+a];q.push(r.x);}}}
    const e=[]; for(let s=0;s<NS;s++) if(cost[b+s]<Infinity) e.push(s); ent[i*W+j]=e;};
  for(let i=0;i<L;i++){const b=(i*W+i+1)*NS; for(const r of [...(lex.get(w[i])||[]),SKIPRULE]) if(C[r.n]<cost[b+r.x]){cost[b+r.x]=C[r.n];back[b+r.x]=[r];} close(i,i+1);}
  for(let len=2;len<=L;len++) for(let i=0;i+len<=L;i++){const j=i+len,b=(i*W+j)*NS; const p=bad&&!tune.gold.has(i+','+j)?bad:0;
    const relax=(r,c,kids)=>{if(c<cost[b+r.x]-1e-9){cost[b+r.x]=c;back[b+r.x]=[r,...kids];}};
    {const rb=((i+1)*W+j)*NS; for(const B of ent[(i+1)*W+j]) for(const r of tbin[B]) if(r.a[0]===w[i]) relax(r,cost[rb+B]+C[r.n]+p,[rb+B]);}
    for(let k=i+1;k<j;k++){const lb=(i*W+k)*NS,rb=(k*W+j)*NS;
      for(const B of ent[k*W+j]){const cb=cost[rb+B]; for(const r of bin[B]){const ca=cost[lb+r.a[0]]; if(ca<Infinity) relax(r,ca+cb+C[r.n]+p,[lb+r.a[0],rb+B]);}}
      for(const D of ent[k*W+j]) for(const r of tern[D]) for(let h=i+1;h<k;h++){const x=(i*W+h)*NS+r.a[0],y=(h*W+k)*NS+r.a[1]; const c=cost[x]+cost[y]; if(c<Infinity) relax(r,c+cost[rb+D]+C[r.n]+p,[x,y,rb+D]);}}
    close(i,j);}
  const root=L*NS+tune.start; if(!(cost[root]<Infinity)) return null;
  const used=[],spans=new Set(); const st=[root]; while(st.length){const v=st.pop(),[r,...k]=back[v]; used.push(r); const c=Math.floor(v/NS),i=Math.floor(c/W),j=c%W; if(j-i>=2) spans.add(i+','+j); st.push(...k);}
  return {used,spans};}
const score=(ts,C)=>{let h=0,n=0,s=0; for(const t of ts){const p=parse(t,C,0); for(const x of p.spans){n++; if(t.gold.has(x)) h++;} s+=p.used.filter(r=>r===SKIPRULE).length;} return [h,n,s];};
const flat=Float64Array.from(rules,r=>r.k==='skip'?10:1);
const bare=x=>names[x].split('@')[0], place=x=>names[x].split('@')[1]||'';
const symClass=x=>{const p=bare(x).split(':'); return p[0]==='c'?p[1]+p[3]:p[0]==='d'?'d'+p[3]:p[0];};
const models={ // what a rule's cost is shared by, and the kind it counts as
  'by specification':[r=>'',r=>r.k],
  'by specification within the kind of symbol':[r=>symClass(r.x),r=>r.k],
  'by specification within the symbol':[r=>bare(r.x),r=>r.k]};
if(CTX) for(const [n,m] of Object.entries(models)) {delete models[n]; models[n+' and its place']=[r=>m[0](r)+'@'+place(r.x),m[1]];}
const oracle=new Map();
function fit(ts,[ctx,kind],extra,bad){
  const cnt=new Map(),tot=new Map(),kinds=new Map();
  for(const r of rules){const c=ctx(r); if(!kinds.has(c)) kinds.set(c,new Set()); kinds.get(c).add(kind(r));}
  for(const t of ts) for(const r of oracle.get(bad).get(t)){const c=ctx(r),k=c+'|'+kind(r); cnt.set(k,(cnt.get(k)||0)+1); tot.set(c,(tot.get(c)||0)+1);}
  return Float64Array.from(rules,r=>{const c=ctx(r); return Math.log2((tot.get(c)||0)+kinds.get(c).size)-Math.log2((cnt.get(c+'|'+kind(r))||0)+1)+(r.k==='skip'?extra:0);});}
const pc=(a)=>`${a[0]} of ${a[1]} (${(100*a[0]/a[1]).toFixed(1)}%), ${a[2]} skipped`;
console.log('one per rule, ten per skip:',pc(score(tunes,flat)),'| folds',[0,1,2,3,4].map(f=>{const r=score(tunes.filter(t=>t.id%5===f),flat);return (100*r[0]/r[1]).toFixed(1);}).join(' '));
if(process.env.BASE==='1') process.exit();
const bads=[5,20,1000], extras=[0,4,8,12,16,24];
for(const bad of bads){const o=new Map(); oracle.set(bad,o); let h=0,n=0,s=0;
  for(const t of tunes){const p=parse(t,flat,bad); o.set(t,p.used); for(const x of p.spans){n++; if(t.gold.has(x)) h++;} s+=p.used.filter(r=>r===SKIPRULE).length;}
  console.log(`training trees, ${bad} per wrong span:`,pc([h,n,s]));}
for(const [name,m] of Object.entries(models)){const sum=[0,0,0],per=[],pick=[];
  for(let f=0;f<5;f++){const tr=tunes.filter(t=>t.id%5!==f),te=tunes.filter(t=>t.id%5===f);
    // the price of a wrong span in the training trees and the extra price of a skip are chosen
    // inside the training tunes
    const inn=(f+1)%5,a=tr.filter(t=>t.id%5!==inn),b=tr.filter(t=>t.id%5===inn); let bx=[0,0],bv=-1;
    for(const bad of bads) for(const x of extras){const [h,n]=score(b,fit(a,m,x,bad)); if(h/n>bv){bv=h/n;bx=[bad,x];}}
    const r=score(te,fit(tr,m,bx[1],bx[0])); per.push((100*r[0]/r[1]).toFixed(1)); pick.push(bx.join('/')); r.forEach((v,i)=>sum[i]+=v);}
  console.log(name+':',pc(sum),'| folds',per.join(' '),'| wrong span / extra bits per skip',pick.join(' '));}
