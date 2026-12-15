// Counts the chord sequences of Steedman's 1984 rules (Grammar/Steedman1984.lean, `fire`) on 12
// notes, in C major, down to one chord a bar, up to a number of chords, and the states of the
// smallest deterministic automaton that recognises them. A test bench, not a proof.
// Usage: node scripts/steedman84_count.js <most chords, 6 to 9> [1 for minor]
const N=12, iv=k=>(((7*k)%12)+12)%12;
const root=a=>a&15, mi=a=>(a&16)!=0, sv=a=>(a&32)!=0, dm=a=>(a&64)!=0, l3=a=>(a&128)!=0, mv=a=>(a&256)!=0, ch=a=>a&127;
const mk=(r,m,s,d,l,v)=>(r%N)|(m?16:0)|(s?32:0)|(d?64:0)|(l?128:0)|(v?256:0);
const plain=a=>(a&112)==0;
const t6=(r,y)=>!dm(y)&&((!mi(y)&&root(y)==(r+iv(1))%N)||(mi(y)&&root(y)==(r+iv(2))%N)||(mi(y)&&sv(y)&&root(y)==(r+iv(5))%N));
const C=String.fromCharCode;
function succ(u,cap,out){
  const n=u.length;
  for(let i=0;i<n;i++){
    const a=u.charCodeAt(i), pre=u.slice(0,i), post=u.slice(i+1);
    if(l3(a)&&!dm(a)&&n<cap){
      out.push(pre+C(mk(root(a),mi(a),false,false,false,mv(a)))+C(mk(root(a),mi(a),sv(a),false,false,mv(a)))+post);
      out.push(pre+C(a&~128)+C(mk(root(a)+iv(-1),false,false,false,false,false))+post);
    }
    if(i+1<n){
      const x=u.charCodeAt(i+1), wok=plain(a)&&!mv(a);
      if(wok&&sv(x)&&!mi(x)&&!dm(x)){ out.push(pre+C(mk(root(x)+iv(1),false,true,false,l3(a),true))+post); out.push(pre+C(mk(root(x)+iv(1),true,true,false,l3(a),true))+post); }
      if(wok&&sv(x)&&mi(x)&&!dm(x)) out.push(pre+C(mk(root(x)+iv(1),false,true,false,l3(a),true))+post);
      if(ch(a)==mk(root(x)+iv(1),false,true,false,false,false)&&!dm(x)) out.push(pre+C(mk(root(x)+iv(-5),mi(x),sv(x),false,l3(a),true))+post);
    }
    if(i+2<n){
      const b=u.charCodeAt(i+1), c=u.charCodeAt(i+2), r=root(a), post3=u.slice(i+3);
      if(plain(a)&&ch(b)==ch(a)&&ch(c)==ch(a)) out.push(u.slice(0,i+1)+C(mk(r+iv(2),true,false,false,l3(b),true))+C(mk(r+iv(4),true,false,false,l3(c),true))+post3);
      if(!sv(a)&&!dm(a)&&ch(b)==ch(a)&&t6(r,c)) out.push(u.slice(0,i+1)+C(mk(r+iv(7),false,true,true,l3(b),true))+u.slice(i+2));
    }
  }
}
function run(cap,m){
  const sk=[mk(0,m,0,0,1,0),mk(0,0,1,0,1,0),mk(iv(-1),m,0,0,1,0),mk(0,m,0,0,1,0),mk(iv(1),0,1,0,1,0),mk(0,m,0,0,1,0)].map(x=>C(x)).join('');
  const seen=new Set([sk]), stack=[sk], out=[], W=new Set();
  while(stack.length){ const u=stack.pop(); out.length=0; succ(u,cap,out);
    let w=''; for(let i=0;i<u.length;i++) w+=C(ch(u.charCodeAt(i))); W.add(w);
    for(const v of out) if(!seen.has(v)){ seen.add(v); stack.push(v);} }
  return [seen.size,W];
}
function dfa(W){
  const kids=[new Map()], end=[false];
  for(const s of W){ let c=0; for(let i=0;i<s.length;i++){ const a=s.charCodeAt(i); let k=kids[c].get(a); if(k===undefined){ kids.push(new Map()); end.push(false); k=kids.length-1; kids[c].set(a,k);} c=k;} end[c]=true; }
  const id=new Int32Array(kids.length), ids=new Map();
  for(let i=kids.length-1;i>=0;i--){ const key=(end[i]?'1':'0')+[...kids[i]].sort((p,q)=>p[0]-q[0]).map(([a,k])=>a+':'+id[k]).join(','); let v=ids.get(key); if(v===undefined){ v=ids.size; ids.set(key,v);} id[i]=v; }
  return ids.size;
}
module.exports={run,dfa,ch,root,mi,sv,dm};
if(require.main===module){
  const cap=+process.argv[2], m=process.argv[3]==='1';
  const [f,W]=run(cap,m); const by={}; for(const s of W) by[s.length]=(by[s.length]||0)+1;
  const al=new Set(); for(const s of W) for(let i=0;i<s.length;i++) al.add(s.charCodeAt(i));
  console.log('cap',cap,'forms',f,'sequences',W.size,JSON.stringify(by),'DFA states',dfa(W),'alphabet',al.size);
}
