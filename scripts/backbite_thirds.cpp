// Trees of cases for the steps P (rails) and J (joints), 3 and 4 unless told otherwise: backbites near the ends of a row, on a ring of many notes.
// g++ -O3 -march=native -fopenmp -std=c++17 -o backbite_thirds scripts/backbite_thirds.cpp
//   backbite_thirds start > start            from any row to fewer joints, or to a block (12 notes in a line, every rail in the row)
//   backbite_thirds sweep > sweep            the block, topped at 0, grows; an end of the row is again near its top
//   backbite_thirds last sweep > last        the same with r = 22, ..., 1 notes left free: the rails above r are known and stay
//   backbite_thirds restart n start > start25, for n = 25    the cases of the start that do not fit in n notes, again, modulo n
//   backbite_thirds resweep n sweep last > sweep25           the same for the sweep
//   backbite_thirds ring n > ring            n notes: from any row to fewer joints, or to the plain row, by rails from its first note
//   NEAR=1 P=1 J=11 DEEP=2 BATCH=6 MOST=400000 backbite_thirds ring 24 > 24.1.11    the same for other steps, for
//                                            scripts/backbite_ring_cert.py; both steps may first be multiplied by a unit modulo n
//   P=1 J=5 DEEP=2 backbite_thirds trim 28 28.1.5 200 > short    a finished tree of `ring`, made shorter in 200 rounds (3 or 4 times), or for SECS seconds
// scripts/backbite_thirds_cert.py turns them into the certificates of MusicConjectures/Paths/BackbiteThirds*.lean.
//
// A case is a partial row: strands of notes, with gaps between them. It is closed by at most K backbites, which may use either end of
// the row (999 reads it backwards), to what is wanted or to a case closed before. Else it is split by a question: in which gap is a
// note, what comes before it, what follows it. Every question that a backbite waits for is tried, and the one that leaves the fewest
// cases open is kept. A case is dropped when some note cannot have its two neighbours. Computation, not proof: the kernel checks it.
#include <bits/stdc++.h>
#include <omp.h>
#include <unistd.h>
using namespace std;
const int OFF=60,SPAN=128,LEN=100,REV=999,CLOSE=777,NONE=999;
enum{LOC,PRE,SUC}; enum Mode{START,SWEEP,LAST,RING};
Mode mode; int P=3,J=4,n=0,K,TOP=4,BLOCK=12,DEEP=4,UP,FREE=22; double FAR; int step[4]={3,-3,4,-4};
int r_free=99;                                   // LAST: the rails from a note above r_free are known, and stay
// AGAIN: the general cases that do not hold for n notes are done again, modulo n. G0: the one in hand; FAMI: the rails from a note above
// r_free are known for it; else LIMIT is the highest rail it may take away. For each general case: usable, it holds for n, and what it needs;
// redone, with the first case again[] of its new tree; ord_, what comes first; free_of, the number of free notes it is for (99: any)
bool AGAIN=false,FAMI=false; int G0=0,LIMIT=99; vector<char> usable,redone; vector<int> again,ord_,free_of;
int M(int v){ if(!n) return v; v%=n; return v<0?v+n:v; }
bool known(int v){ v=M(v); return v>r_free&&v<=n-BLOCK; }
bool rail(int a,int b){ return n?M(a-b)==P||M(b-a)==P:abs(a-b)==P; }

struct Row{ int len=0; signed char v[LEN]; bool gap[LEN]; void add(int a,bool g){ v[len]=a; gap[len++]=g; } }; // gap[i]: after note i
struct Where{ signed char a[SPAN]; Where(const Row&s){ memset(a,-1,SPAN); for(int i=0;i<s.len;i++) a[s.v[i]+(n?0:OFF)]=i; }
  int operator[](int v)const{ if(n) return a[M(v)]; return v+OFF<0||v+OFF>=SPAN?-1:a[v+OFF]; } };
struct Quest{ int kind=-1,v=0; bool operator<(const Quest&o)const{ return tie(kind,v)<tie(o.kind,o.v); } };
struct Case{ Row s; int par=-1; Quest q; vector<pair<int,int>> kids; int rank=0; vector<int> mv; int to=-1; int guide=-1,top=NONE; int need=NONE; bool clash=false; };
// rank > 0: closed; to: the case it leads to, or -1, -2 (a block), -3 (a complete row); guide: the same case in the tree of the sweep;
// top: the highest rail that the backbites of a case, and of those it leads to, take away
thread_local int BELOW=INT_MAX;                    // trim: only the cases treated before this one
size_t MOST=200000; int BATCH=6; time_t T0=time(0),TP=0; vector<Case> T; thread_local const set<int>*LEFT_OUT=nullptr; thread_local mt19937*DICE=nullptr; map<vector<int>,int> root,main_root,fam_root; int base=0;

bool con(const Row&s,const Where&w,int u,int v){ int a=w[u],b=w[v]; if(a<0||b<0) return false; if(a>b) swap(a,b); return b==a+1&&!s.gap[a]; }
Row reversed(const Row&s){ Row t; t.len=s.len; for(int i=0;i<s.len;i++){ t.v[i]=s.v[s.len-1-i]; if(i<s.len-1) t.gap[i]=s.gap[s.len-2-i]; } t.gap[s.len-1]=false; return t; }
Row turned(const Row&s,int j){ Row t=s; for(int i=0;i<j;i++){ t.v[i]=s.v[j-1-i]; if(i<j-1) t.gap[i]=s.gap[j-2-i]; } t.gap[j-1]=false; return t; }

/* what is wanted */
// the block topped at 0 has grown by this many notes; -1: it is broken
int grown(const Row&s,const Where&w){ for(int c=1-P;c<=0;c++) for(int v=c;v>c-P*(DEEP-1);v-=P) if(!con(s,w,v,v-P)) return -1; int b=0; while((!n||b<n)&&con(s,w,b+1-P,b+1)) b++; return b; }
bool near_top(int x,int b){ if(n) return M(x-b+P-1)<=TOP+P-1; return b+1-P<=x&&x<=b+TOP; }
bool block(const Row&s,const Where&w){ int x=s.v[0]; for(int e:{1,-1}) for(int d=P-1;d>=-TOP;d--){ int top=x+e*d; bool ok=true; for(int i=0;i+P<BLOCK&&ok;i++) ok=con(s,w,top-e*i,top-e*(i+P)); if(ok) return true; } return false; }
// the plain row: by rails from its first note, ring after ring, each from the note above the last start (one ring, or three)
bool complete(const Row&s){ if(s.len<n) return false; int x=s.v[0],e=M(s.v[1]-x)==P?1:-1,k=n/__gcd(n,P); for(int i=0;i<n;i++) if((i<n-1&&s.gap[i])||s.v[i]!=M(x+e*(P*i+(J-P)*(i/k)))) return false; return true; }

/* cases closed before */
struct Try{ map<Quest,double> need; vector<int> mv; int to=-1; };
// how a row with a block begins
vector<int> beginning(const Row&s,const Where&w){ vector<pair<int,int>> z; for(int c=1-P;c<=0;c++){ int a=w[c],b=w[c-P*(DEEP-1)]; z.push_back({min(a,b),a<b?c+100:a>b?c-100:c}); } sort(z.begin(),z.end()); vector<int> k={n?M(s.v[0]+P-1)-P+1:s.v[0]}; for(auto&t:z) k.push_back(t.second); return k; }
// the answer that the row s gives to the question of N, or NONE: it is not known yet
int answer(const Row&s,const Where&w,const Case&N){ int a=w[N.q.v]; if(a<0) return NONE;
  if(N.q.kind==LOC){ int best=-1,key=NONE; for(int i=0;i<N.s.len;i++) if(N.s.gap[i]){ int z=w[N.s.v[i]]; if(z<a&&z>best){ best=z; key=N.s.v[i]; } } return key; }
  if(N.q.kind==PRE) return a==0||s.gap[a-1]?NONE:s.v[a-1];
  return s.gap[a]?NONE:a==s.len-1?CLOSE:s.v[a+1]; }
// go down the tree from the case m, as the row s answers; closed says where to stop. -1: no such case
template<class F> int follow(const Row&s,int m,F closed,Try*c,double w,int x=0,int e=1){ Where o(s);
  while(m>=0&&!closed(T[m])){ const Case&N=T[m]; if(N.q.kind<0) return -1; int k=answer(s,o,N); if(k==NONE){ if(c&&(N.q.kind==LOC)==(o[N.q.v]<0)&&o[N.q.v]!=0) c->need[{N.q.kind,M(x+e*N.q.v)}]+=w*.3; return -1; }
    int next=-1; for(auto&z:N.kids) if(z.first==k||(N.q.kind&&k!=CLOSE&&z.first!=CLOSE&&M(z.first)==M(k))) next=z.second; m=next; if(m>=0&&T[m].clash) return -1; } return m; }
// the row seen from its first note, in the direction of its first step
bool seen(const Row&s,Row&t,int&e){ int x=s.v[0],d=M(s.v[1]-x); e=n?(d==P||d==J?1:-1):(d>0?1:-1); t=s; for(int i=0;i<s.len;i++){ int v=M(e*(s.v[i]-x)); if(!n&&(v+OFF<0||v+OFF>=SPAN)) return false; t.v[i]=v; } return true; }
bool same_(int kind,int k,int z){ return z==k||(kind&&k!=CLOSE&&z!=CLOSE&&M(z)==M(k)); }
bool okref(int m){ return (redone[m]||(usable[m]&&ord_[m]<ord_[G0]))&&(mode==START||free_of[m]<99||T[m].top<=LIMIT); }
int walk(const Row&s,int m,Try*c,double w,int x=0,int e=1){ Where o(s); while(m>=0){ if(okref(m)) return redone[m]?again[m]:m; if(again[m]>=0&&(m==G0||mode==START||free_of[m]<99||T[m].top<=LIMIT)) return follow(s,again[m],[](const Case&N){ return N.rank>0; },c,w,x,e); const Case&N=T[m]; if(N.q.kind<0) return -1; int k=answer(s,o,N); if(k==NONE){ if(c&&(N.q.kind==LOC)==(o[N.q.v]<0)&&o[N.q.v]!=0) c->need[{N.q.kind,M(x+e*N.q.v)}]+=w*.3; return -1; }
    int next=-1; for(auto&z:N.kids) if(same_(N.q.kind,k,z.first)) next=z.second; m=next; if(m>=0&&T[m].clash) return -1; } return m; }
int before(const Row&s,Try&c,double w){ auto done=[](const Case&N){ return N.rank>0&&N.rank<BELOW&&!(LEFT_OUT&&LEFT_OUT->count(&N-T.data())); };
  if(AGAIN){ if(mode==START){ Row t; int e; if(s.gap[0]||!seen(s,t,e)) return -1; auto it=main_root.find({t.v[1]}); return it==main_root.end()?-1:walk(t,it->second,&c,w,s.v[0],e); }
    auto k=beginning(s,Where(s)); if(FAMI){ auto it=fam_root.find(k); int m=it==fam_root.end()?-1:walk(s,it->second,&c,w); if(m>=0) return m; } auto it=main_root.find(k); return it==main_root.end()?-1:walk(s,it->second,&c,w); }
  if(mode==START||mode==RING){ Row t; int e; if(s.gap[0]||!seen(s,t,e)) return -1; auto it=root.find({t.v[1]}); return it==root.end()?-1:follow(t,it->second,done,&c,w,s.v[0],e); }
  auto k=beginning(s,Where(s)); auto it=root.find(k); int m=it==root.end()?-1:follow(s,it->second,done,&c,w); if(m>=0||mode==SWEEP) return m;
  it=main_root.find(k); return it==main_root.end()?-1:follow(s,it->second,[](const Case&N){ return N.top<=r_free; },nullptr,w); }

/* backbites */
bool close_(const Row&s,Try&c,int depth,int last,double w,int extra);
bool either(const Row&s,Try&c,int depth=0,int last=NONE,double w=1,int extra=0){ if(close_(s,c,depth,last,w,extra)) return true; if(s.gap[s.len-1]) return false;
  c.mv.push_back(REV); if(close_(reversed(s),c,depth,NONE,w,extra)) return true; c.mv.pop_back(); return false; }
// extra: joints made less joints taken away
bool close_(const Row&s,Try&c,int depth,int last,double w,int extra){ Where o(s); int x=s.v[0]; bool moved=c.mv.size()>0,ask=moved,line=mode==START||mode==RING;
  if(line){ if(extra<0){ c.to=-1; return true; } if(mode==START&&block(s,o)){ c.to=-2; return true; } if(mode==RING&&complete(s)){ c.to=-3; return true; } ask=moved&&extra<=0; }
  else { int b=grown(s,o); if(b>=1&&near_top(x,b)){ c.to=-1; return true; } ask=moved&&b==0&&near_top(x,0); }
  if(ask){ int m=before(s,c,w); if(m>=0){ c.to=m; return true; } }
  if(depth==K) return false;
  for(int k=0;k<4;k++){ int y=M(x+step[k]); if(y==last||(!n&&(y+OFF<4||y+OFF>=SPAN-4))) continue; int j=o[y]; double u=w*(k<2?1.5:1);
    if(j<0){ c.need[{LOC,y}]+=u; continue; } if(j==1&&!s.gap[0]) continue; if(s.gap[j-1]){ c.need[{PRE,y}]+=u; c.need[{SUC,y}]+=u*.9; continue; }
    int z=s.v[j-1]; bool cut=rail(z,y); if(mode==LAST&&cut&&(AGAIN?known(M(z-y)==P?y:z):min(z,y)>r_free)) continue; int more=line?extra+(k>1)-!cut:0; if(more>UP) continue;
    c.mv.push_back(y); if(either(turned(s,j),c,depth+1,y,w*.12,more)) return true; c.mv.pop_back(); }
  return false; }

/* questions */
// no row looks like s: a known rail is missing, or some note has too few neighbours left. A last strand that cannot go on is marked so
bool impossible(Row&s){ if(n&&s.len==n) s.gap[n-1]=false; Where o(s);
  if(mode==LAST&&AGAIN&&FAMI) for(int i=0;i<s.len;i++){ int v=s.v[i],L=i&&!s.gap[i-1]?s.v[i-1]:NONE,R=i+1<s.len&&!s.gap[i]?s.v[i+1]:NONE,open=(i&&s.gap[i-1])+s.gap[i],u=M(v+P),d=M(v-P),miss=(known(v)&&L!=u&&R!=u)+(known(v-P)&&L!=d&&R!=d); if(miss>open) return true; }
  else if(mode==LAST&&!AGAIN) for(int i=0;i<s.len;i++){ int v=s.v[i]; if(v<=r_free) continue; int L=i&&!s.gap[i-1]?s.v[i-1]:NONE,R=i+1<s.len&&!s.gap[i]?s.v[i+1]:NONE,open=(i&&s.gap[i-1])+s.gap[i],miss=(L!=v+P&&R!=v+P)+(v-P>r_free&&L!=v-P&&R!=v-P); if(miss>open) return true; }
  auto free=[&](int v){ int a=o[v]; return a<0||s.gap[a]||(a>0&&s.gap[a-1]); }; set<int> new_; int one=!s.gap[s.len-1];
  for(int i=0;i<s.len;i++) for(int d:step) if(o[M(s.v[i]+d)]<0) new_.insert(M(s.v[i]+d));
  for(int v:new_){ int k=0; for(int d:step) k+=free(M(v+d)); if(k==0||(k==1&&++one>1)) return true; }
  for(int i=0;i<s.len;i++) if(s.gap[i]){ auto goes=[&](int v,int j){ for(int d:step){ int a=o[M(v+d)]; if(a<0||a==j) return true; } return false; };
    if(!goes(s.v[i],i+1)){ if(i<s.len-1) return true; s.gap[i]=false; break; } if(i+1<s.len&&!goes(s.v[i+1],i)) return true; }
  return false; }
bool can_ask(const Row&s,const Where&o,Quest z){ if(!n&&(mode==SWEEP||mode==LAST)&&z.v<=-P*(DEEP-1)) return false; int a=o[z.v]; if(z.kind==LOC) return a<0; if(a<0) return false; return z.kind==PRE?a>0&&s.gap[a-1]:s.gap[a]; }
vector<pair<int,Row>> answers(const Row&s,Quest z){ vector<pair<int,Row>> R; Where o(s); auto add=[&](int k,Row t){ if(t.len<LEN-2&&!impossible(t)) R.push_back({k,t}); };
  auto put=[&](int at,int v,bool g,bool h){ Row t; for(int i=0;i<at;i++) t.add(s.v[i],i==at-1?g:s.gap[i]); t.add(v,h); for(int i=at;i<s.len;i++) t.add(s.v[i],s.gap[i]); return t; };
  auto join=[&](int i){ Row t=s; t.gap[i]=false; return t; };
  if(z.kind==LOC){ for(int i=0;i<s.len;i++) if(s.gap[i]) add(s.v[i],put(i+1,z.v,true,true)); return R; }
  int a=o[z.v]; if(z.kind==SUC&&a==s.len-1) add(CLOSE,join(a));
  for(int d:step){ int u=M(z.v+d),b=o[u]; if(z.kind==PRE){ if(b<0) add(u,put(a,u,true,false)); else if(b==a-1) add(u,join(b)); } else if(b<0) add(u,put(a+1,u,false,true)); else if(b==a+1) add(u,join(a)); }
  return R; }
string text(const Row&s){ string r="["; for(int i=0;i<s.len;i++){ r+=to_string(s.v[i]); r+=s.gap[i]?(i+1<s.len?"] [":"]"):" "; } return r+(s.gap[s.len-1]?"":" END"); }

/* the tree */
struct Result{ bool won=false; Try c; Quest q; vector<pair<int,Row>> kids; vector<char> ok; int guide=-1; };
// how far the note v is from the first one: in notes, or, with NEAR=1, in steps of either kind, much the best when J is large
double away(int v){ static bool near=getenv("NEAR"); if(!n) return abs(v); if(!near) return min(v,n-v);
  static vector<int> d=[]{ vector<int> d(n,-1),q={0}; d[0]=0; for(size_t i=0;i<q.size();i++) for(int s:step){ int w=M(q[i]+s); if(d[w]<0){ d[w]=d[q[i]]+1; q.push_back(w); } } return d; }(); return d[v]; }
Result look(const Case&N){ Result r; const Row&s=N.s; Where o(s); auto fine=[](const Case&N){ return N.top<=r_free; }; int m=-1;
  if(AGAIN){ m=N.guide; while(m>=0&&!okref(m)&&T[m].q.kind>=0){ int k=answer(s,o,T[m]); if(k==NONE) break; int next=-1; for(auto&z:T[m].kids) if(same_(T[m].q.kind,k,z.first)) next=z.second; m=next; if(m>=0&&T[m].clash) m=-1; }
    if(m>=0&&okref(m)){ r.won=true; r.c.to=redone[m]?again[m]:m; return r; } if(m>=0&&(T[m].q.kind<0||!can_ask(s,o,{T[m].q.kind,M(T[m].q.v)}))) m=-1; }
  else if(mode==LAST){ m=N.guide; while(m>=0&&!fine(T[m])&&T[m].q.kind>=0){ int k=answer(s,o,T[m]); if(k==NONE) break; int next=-1; for(auto&z:T[m].kids) if(z.first==k) next=z.second; m=next; }
    if(m>=0&&fine(T[m])){ r.won=true; r.c.to=m; return r; } if(m>=0&&(T[m].q.kind<0||!can_ask(s,o,T[m].q))) m=-1; }
  if(either(s,r.c)){ r.won=true; return r; }
  int lo=mode==LAST?1-P:-J-1,hi=mode==LAST?r_free+P:J+1; for(int v=lo;v<=hi;v++) for(int k=0;k<3;k++) if(can_ask(s,o,{k,M(v)})) r.c.need[{k,M(v)}]+=1e-3;
  if(mode==RING&&none_of(r.c.need.begin(),r.c.need.end(),[&](auto&u){ return can_ask(s,o,u.first); })) for(int v=0;v<n;v++) for(int k=0;k<3;k++) r.c.need[{k,v}]+=1e-3;
  vector<pair<double,Quest>> l; for(auto&u:r.c.need) if(can_ask(s,o,u.first)) l.push_back({u.second,u.first}); stable_sort(l.begin(),l.end(),[](auto&a,auto&b){ return a.first>b.first; });
  if(m>=0) l.insert(l.begin(),{1.,Quest{T[m].q.kind,M(T[m].q.v)}}); double best=1e9; bool first=m>=0;
  for(auto&u:l){ auto ch=answers(s,u.second); vector<char> ok; int bad=0; for(auto&t:ch){ bool g=false; if(first){ int k=-1; for(auto&z:T[m].kids) if(same_(AGAIN,t.first,z.first)&&!T[z.second].clash) k=z.second; k=k<0?-1:AGAIN?walk(t.second,k,nullptr,1):follow(t.second,k,fine,nullptr,1); g=k>=0; } Try c; g=g||either(t.second,c); ok.push_back(g); bad+=!g; }
    int v=u.second.v; double sc=(bad+.02)*(1+FAR*away(v)*(first?.1:1))/(.3+pow(u.first,.3))*(first?.3:1); if(DICE) sc*=exp(normal_distribution<double>(0,.5)(*DICE)); if(ch.empty()) sc=-2;
    if(sc<best){ best=sc; r.q=u.second; r.kids=ch; r.ok=ok; r.guide=first?m:-1; } first=false; if(!bad) break; }
  return r; }
// true when every case is closed
bool grow_tree(){ int bt=0; map<int,int> left,depth; set<pair<double,int>> H; for(size_t i=base;i<T.size();i++) H.insert({0,i});
  auto finish=[&](int i){ for(;;){ T[i].rank=bt; i=T[i].par; if(i<0||--left[i]) return; } };
  while(!H.empty()){ bt++; if(time(0)>=TP+15){ TP=time(0); fprintf(stderr,"%lds cases %zu open %zu, first %s\n",(long)(TP-T0),T.size()-base,H.size(),text(T[H.begin()->second].s).c_str()); } vector<int> cur; while(!H.empty()&&cur.size()<(size_t)BATCH){ cur.push_back(H.begin()->second); H.erase(H.begin()); } vector<Result> R(cur.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t i=0;i<cur.size();i++) R[i]=look(T[cur[i]]);
    for(size_t i=0;i<cur.size();i++){ int c=cur[i]; Result&r=R[i]; if(r.won){ T[c].mv=r.c.mv; T[c].to=r.c.to; finish(c); continue; }
      if(r.q.kind<0){ fprintf(stderr,"no question left: %s\n",text(T[c].s).c_str()); return false; }
      T[c].q=r.q; left[c]=r.kids.size(); if(r.kids.empty()){ finish(c); continue; }
      for(size_t j=0;j<r.kids.size();j++){ Case N; N.s=r.kids[j].second; N.par=c; if(r.guide>=0) for(auto&z:T[r.guide].kids) if(same_(AGAIN,r.kids[j].first,z.first)&&!T[z.second].clash) N.guide=z.second; int h=T.size(); T[c].kids.push_back({r.kids[j].first,h}); T.push_back(N); depth[h]=depth[c]+1; H.insert({depth[h]-(r.ok[j]?3:0),h}); } }
    if(T.size()>base+(AGAIN?60000u:MOST)) return false; }
  return true; }
// subtrees of a chosen size are grown again, with a little chance in the choice of questions, and kept when shorter
int WON=0;
void regrow(const vector<char>&keep,int r,unsigned seed){ int E=T.size(); static const int size_[]={8,25,80,14,250,40}; int most=size_[r%6]; vector<int> sub(E,1); vector<vector<int>> from(E);
  function<int(int)> count=[&](int i){ int k=1; for(auto&z:T[i].kids) k+=count(z.second); return sub[i]=k; }; for(int i=0;i<E;i++) if(T[i].par<0) count(i);
  for(int i=0;i<E;i++) if(keep[i]&&T[i].to>=0) from[T[i].to].push_back(i);
  vector<int> pick; for(int i=0;i<E;i++) if(keep[i]&&T[i].q.kind>=0&&sub[i]>2&&sub[i]<=most&&(T[i].par<0||sub[T[i].par]>most)) pick.push_back(i);
  vector<vector<Case>> New(pick.size());
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t a=0;a<pick.size();a++){ int i=pick[a]; set<int> S; vector<int> q; for(auto&z:T[i].kids) q.push_back(z.second); while(!q.empty()){ int j=q.back(); q.pop_back(); S.insert(j); for(auto&z:T[j].kids) q.push_back(z.second); }
    vector<int> st; for(int j:S) for(int f:from[j]) if(!S.count(f)){ st.push_back(j); break; } while(!st.empty()){ int j=st.back(); st.pop_back(); if(!S.erase(j)) continue; if(T[j].to>=0&&S.count(T[j].to)) st.push_back(T[j].to); for(auto&z:T[j].kids) st.push_back(z.second); }
    size_t old=S.size(); if(old<2) continue; mt19937 dice(seed+a); BELOW=T[i].rank; LEFT_OUT=&S; DICE=&dice;
    vector<Case> N(1); N[0].s=T[i].s; bool ok=true; for(size_t j=0;j<N.size()&&ok;j++){ Result R=look(N[j]); if(R.won){ N[j].mv=R.c.mv; N[j].to=R.c.to; continue; } if(R.q.kind<0){ ok=false; break; } N[j].q=R.q; for(auto&u:R.kids){ Case C; C.s=u.second; C.par=j; N[j].kids.push_back({u.first,(int)N.size()}); N.push_back(C); } ok=N.size()-1<old; }
    BELOW=INT_MAX; LEFT_OUT=nullptr; DICE=nullptr; if(ok) New[a]=N; }
  WON=0; for(size_t a=0;a<pick.size();a++) if(New[a].size()){ WON++; int i=pick[a],o=T.size()-1; for(size_t j=0;j<New[a].size();j++){ Case C=New[a][j]; for(auto&z:C.kids) z.second+=o; if(!j){ T[i].q=C.q; T[i].kids=C.kids; T[i].mv=C.mv; T[i].to=C.to; } else { C.par=C.par?C.par+o:i; T.push_back(C); } } } }
// a closed tree made shorter: with every case closed, those split by a question are tried again, for one lead to a case that comes before
// them in an order where nothing leads to a later one (rounds 0 and 1), or grown again (the other rounds); then only what the first two
// cases need is kept
void trim(int rounds){ mt19937 g(1); auto sizes=[&](vector<char>*keep){ vector<char> k(T.size(),0); vector<int> q; for(auto&u:root) q.push_back(u.second); size_t c=0; while(!q.empty()){ int i=q.back(); q.pop_back(); if(k[i]) continue; k[i]=1; c++; if(T[i].to>=0) q.push_back(T[i].to); for(auto&z:T[i].kids) q.push_back(z.second); } if(keep) *keep=k; return c; };
  int secs=getenv("SECS")?atoi(getenv("SECS")):INT_MAX; for(int r=0;r<rounds&&time(0)-T0<secs;r++){ int E=T.size(); vector<double> big(E,1); vector<int> left(E,0); vector<vector<int>> up(E); vector<char> keep; sizes(&keep);
    for(int i=E-1;i>=0;i--) if(T[i].par>=0&&T[i].par<i) big[T[i].par]+=big[i];
    for(int i=0;i<E;i++){ if(T[i].to>=0){ up[T[i].to].push_back(i); left[i]++; } for(auto&z:T[i].kids){ up[z.second].push_back(i); left[i]++; } }
    // the order: small ones first, at random
    set<pair<double,int>> H; auto put=[&](int i){ H.insert({T[i].q.kind<0?0:big[i]*exp(normal_distribution<double>(0,r?1.5:0)(g)),i}); }; for(int i=0;i<E;i++) if(!left[i]) put(i);
    int c=0; while(!H.empty()){ int i=H.begin()->second; H.erase(H.begin()); T[i].rank=++c; for(int j:up[i]) if(!--left[j]) put(j); } if(c<E){ fprintf(stderr,"a circle\n"); exit(1); }
    if(r>=2){ regrow(keep,r,g()); goto tidy; }
    { vector<Result> R(E); int won=0;
    #pragma omp parallel for schedule(dynamic,4) reduction(+:won)
    for(int i=0;i<E;i++) if(keep[i]&&T[i].q.kind>=0){ BELOW=T[i].rank; R[i].won=either(T[i].s,R[i].c); won+=R[i].won; BELOW=INT_MAX; }
    for(int i=0;i<E;i++) if(R[i].won){ T[i].mv=R[i].c.mv; T[i].to=R[i].c.to; T[i].kids.clear(); T[i].q=Quest(); }
    WON=won; }
    tidy:
    E=T.size();
    // away with the rest; a case whose question is gone stands alone
    sizes(&keep); vector<int> id(E,-1); vector<Case> N; for(int i=0;i<E;i++) if(keep[i]){ id[i]=N.size(); N.push_back(T[i]); } vector<char> kid(N.size(),0);
    for(auto&x:N){ if(x.to>=0) x.to=id[x.to]; for(auto&z:x.kids) z.second=id[z.second]; } for(size_t i=0;i<N.size();i++) N[i].par=-1; for(size_t i=0;i<N.size();i++) for(auto&z:N[i].kids) N[z.second].par=i; for(auto&u:root) u.second=id[u.second];
    T=N; fprintf(stderr,"round %d: %d closed at once, %zu cases left\n",r,WON,T.size()); } }
void print(){ for(size_t i=base;i<T.size();i++){ auto&N=T[i]; printf("%zu %d %s |",i-base,N.par<0?-1:N.par-base,text(N.s).c_str());
    if(N.q.kind<0){ printf("W %d %s",N.rank,N.to<0?to_string(N.to).c_str():N.to<base?("M"+to_string(N.to)).c_str():to_string(N.to-base).c_str()); for(int m:N.mv) printf(" %d",m); } else printf("Q %d %d %d",N.q.kind,N.q.v,N.rank); puts(""); } }
void begin_line(){ for(int f:{P,J}){ Case N; N.s.add(0,false); N.s.add(f,true); root[{f}]=T.size(); T.push_back(N); } }
void begin_block(){ for(int e=1-P;e<=TOP;e++){ vector<int> tops; for(int c=1-P;c<=0;c++) if(c!=e) tops.push_back(c);
    do for(int m=0;m<1<<tops.size();m++){ Case N; auto strand=[&](int c,bool up){ for(int i=0;i<DEEP;i++) N.s.add(up?c-P*(DEEP-1-i):c-P*i,i==DEEP-1); }; if(e<=0) strand(e,false); else N.s.add(e,true); for(size_t i=0;i<tops.size();i++) strand(tops[i],m>>i&1);
      if(!impossible(N.s)){ root[beginning(N.s,Where(N.s))]=T.size(); T.push_back(N); } } while(next_permutation(tops.begin(),tops.end())); } }
// the tree of the sweep, read again
void read(const char*file,bool fam=false){ ifstream f(file); string l; while(getline(f,l)){ Case N; size_t a=l.find('['),b=l.find('|'); { stringstream h(l.substr(0,a)); int i; h>>i>>N.par; } string s=l.substr(a,b-a); bool end=s.find("END")!=string::npos;
    for(size_t i=0;i<s.size();){ if(s[i]=='-'||isdigit(s[i])){ size_t k; int v=stoi(s.substr(i),&k); N.s.add(v,false); i+=k; } else { if(s[i]==']') N.s.gap[N.s.len-1]=true; i++; } } if(end) N.s.gap[N.s.len-1]=false;
    stringstream h(l.substr(b+1)); char c; h>>c; if(c=='W'){ h>>N.rank>>N.to; int m; while(h>>m) N.mv.push_back(m); } else h>>N.q.kind>>N.q.v>>N.rank; T.push_back(N); }
  map<int,vector<int>> kids; for(size_t i=0;i<T.size();i++) if(T[i].par>=0) kids[T[i].par].push_back(i); else main_root[mode==START||mode==RING?vector<int>{T[i].s.v[1]}:beginning(T[i].s,Where(T[i].s))]=i;
  Mode was=mode; if(!fam) mode=SWEEP; for(size_t i=0;i<T.size();i++) if(T[i].q.kind>=0){ map<string,int> m; for(int j:kids[i]) m[text(T[j].s)]=j; for(auto&c:answers(T[i].s,T[i].q)) T[i].kids.push_back({c.first,m.at(text(c.second))}); } mode=was;
  vector<int> id(T.size()); iota(id.begin(),id.end(),0); sort(id.begin(),id.end(),[](int a,int b){ return T[a].rank!=T[b].rank?T[a].rank<T[b].rank:a>b; });
  for(int i:id){ int top=-NONE; if(T[i].q.kind<0){ Row u=T[i].s; for(int y:T[i].mv){ if(y==REV){ u=reversed(u); continue; } int j=Where(u)[y],z=u.v[j-1]; if(rail(z,y)) top=max(top,min(z,y)); u=turned(u,j); } if(T[i].to>=0) top=max(top,T[T[i].to].top); } else for(auto&z:T[i].kids) top=max(top,T[z.second].top); T[i].top=top; } }
vector<map<vector<int>,int>> famroots(23);
void append(vector<Case>&S,int off){ for(auto&c:T){ if(c.par>=0) c.par+=off; if(c.to<=-1000) c.to=-1000-c.to; else if(c.to>=0) c.to+=off; for(auto&z:c.kids) z.second+=off; } S.insert(S.end(),T.begin(),T.end()); T=S; }
// the general trees, all together: main, then each family
void load_all(const char*sw,const char*la){ mode=LAST; n=0; r_free=99; read(sw); auto mr=main_root; free_of.assign(T.size(),99); map<int,vector<string>> F; { ifstream f(la); string l; int r=0; while(getline(f,l)) if(l[0]=='#') r=stoi(l.substr(2)); else F[r].push_back(l); }
  string tmp="/tmp/fam"+to_string(getpid());
  for(int r=21;r>=1;r--){ r_free=r; vector<Case> S=T; int off=S.size(); T.clear(); { ofstream o(tmp); for(auto l:F[r]){ size_t w=l.find("|W"); if(w!=string::npos){ stringstream h(l.substr(w+2)); int rk; string to; h>>rk>>to; string rest; getline(h,rest); if(to[0]=='M') to=to_string(-1000-stoi(to.substr(1))); l=l.substr(0,w+2)+" "+to_string(rk)+" "+to+rest; } o<<l<<"\n"; } } main_root.clear(); read(tmp.c_str(),true); famroots[r]=main_root; for(auto&u:famroots[r]) u.second+=off; append(S,off); free_of.resize(T.size(),r); }
  main_root=mr; unlink(tmp.c_str()); }
// need: the stretch of a case, with the questions below it, and the notes around it, fits in a ring of so many; clash: a note twice, modulo N
void stretches(int N){ int E=T.size(); vector<int> lo(E,999),hi(E,-999); for(int i=E-1;i>=0;i--){ auto&c=T[i]; set<int> u; for(int j=0;j<c.s.len;j++){ int v=c.s.v[j]; lo[i]=min(lo[i],v); hi[i]=max(hi[i],v); if(!u.insert(((v%N)+N)%N).second) c.clash=true; }
    if(c.q.kind>=0){ int d=c.q.kind==LOC?0:J; lo[i]=min(lo[i],c.q.v-d); hi[i]=max(hi[i],c.q.v+d); } for(auto&z:c.kids){ lo[i]=min(lo[i],lo[z.second]); hi[i]=max(hi[i],hi[z.second]); } c.need=hi[i]-lo[i]+5; } }
// the general cases reached from `starts` that do not fit in N notes, one after the other
bool plan(int N,vector<int> starts){ int E=T.size(); stretches(N); n=N; ord_.resize(E); usable.assign(E,0); redone.assign(E,0); again.assign(E,-1); for(int i=0;i<E;i++) ord_[i]=T[i].rank+(free_of[i]<99?10000000:0);
  vector<int> id(E); iota(id.begin(),id.end(),0); sort(id.begin(),id.end(),[&](int a,int b){ return ord_[a]!=ord_[b]?ord_[a]<ord_[b]:a>b; });
  auto refresh=[&]{ vector<char> dep(E,1); for(int i:id){ if(T[i].to>=0) dep[i]=usable[T[i].to]||redone[T[i].to]; for(auto&z:T[i].kids) dep[i]&=dep[z.second]; usable[i]=dep[i]&&T[i].need<=N; } };
  set<pair<int,int>> todo; vector<char> seen_(E,0); vector<int> st=starts; while(!st.empty()){ int g=st.back(); st.pop_back(); if(seen_[g]) continue; seen_[g]=1; if(T[g].need>N) todo.insert({ord_[g],-g}); vector<int> q={g}; while(!q.empty()){ int i=q.back(); q.pop_back(); if(T[i].to>=0) st.push_back(T[i].to); for(auto&z:T[i].kids) q.push_back(z.second); } }
  int cases=0; for(auto&u:todo){ int g=-u.second; refresh(); G0=g; base=T.size(); FAMI=free_of[g]<99; r_free=LIMIT=FAMI?free_of[g]:T[g].top; if(FAMI) fam_root=famroots[free_of[g]];
    Case C; C.s=T[g].s; C.guide=g; bool cl=false; { set<int> z; for(int i=0;i<C.s.len;i++){ C.s.v[i]=M(C.s.v[i]); if(!z.insert(C.s.v[i]).second) cl=true; } } if(cl||impossible(C.s)){ redone[g]=2; again[g]=T.size(); C.rank=1; T.push_back(C); printf("# %d impossible %d\n",g,again[g]); continue; }
    again[g]=T.size(); T.push_back(C); if(!grow_tree()){ fprintf(stderr,"stuck at entry %d fam %d: %s\n",g,free_of[g],text(T[g].s).c_str()); return false; } redone[g]=1; printf("# %d %d\n",g,base); print(); cases+=T.size()-base; }
  fprintf(stderr,"n %d entries redone %zu cases %d\n",N,todo.size(),cases); return true; }
int main(int ac,char**av){ string m=ac>1?av[1]:""; bool ok=true; auto env=[](const char*a,int d){ return getenv(a)?atoi(getenv(a)):d; };
  P=env("P",3); J=env("J",4); TOP=J; DEEP=env("DEEP",P==3?4:(J+P)/P+1); BLOCK=P*DEEP; FREE=env("FREE",22); MOST=env("MOST",200000); BATCH=env("BATCH",m=="last"?8:2); { int t[4]={P,-P,J,-J}; copy(t,t+4,step); }
  if(m=="start"){ mode=START; K=env("K",10); UP=env("UP",5); FAR=3; begin_line(); ok=grow_tree(); print(); }
  else if(m=="ring"&&ac>2){ mode=RING; n=atoi(av[2]); K=env("K",7); UP=env("UP",3); FAR=3; begin_line(); ok=grow_tree(); print(); }
  else if(m=="trim"&&ac>4){ mode=RING; n=atoi(av[2]); K=env("K",7); UP=env("UP",3); read(av[3]); root=main_root; for(auto&u:root) if(u.second>1) return 1; trim(atoi(av[4])); print(); }
  else if(m=="restart"&&ac>3){ mode=START; read(av[3]); free_of.assign(T.size(),99); AGAIN=true; K=8; UP=5; FAR=3; vector<int> R; for(auto&u:main_root) R.push_back(u.second); ok=plan(atoi(av[2]),R); base=T.size(); }
  else if(m=="resweep"&&ac>4){ int N=atoi(av[2]); load_all(av[3],av[4]); AGAIN=true; mode=LAST; K=9; UP=99; FAR=3; vector<int> R; int top=min(N-BLOCK,22); r_free=99; for(int r=1;r<=top;r++) for(auto&u:main_root){ if(r==22||T[u.second].top<=r) R.push_back(u.second); else { auto it=famroots[r].find(u.first); if(it!=famroots[r].end()) R.push_back(it->second); } } ok=plan(N,R); base=T.size(); }
  else if(m=="sweep"){ mode=SWEEP; K=env("K",11); UP=env("UP",99); FAR=1; begin_block(); ok=grow_tree(); print(); }
  else if(m=="last"&&ac>2){ mode=LAST; K=env("K",9); UP=99; FAR=3; read(av[2]); base=T.size(); for(int r=FREE;r>=1&&ok;r--){ r_free=r; T.resize(base); root.clear();
      for(auto&u:main_root){ Case N; N.s=T[u.second].s; if(impossible(N.s)) continue; N.guide=u.second; root[u.first]=T.size(); T.push_back(N); }
      ok=grow_tree(); printf("# %d\n",r); print(); fprintf(stderr,"%d free: %zu cases\n",r,T.size()-base); } }
  else { fprintf(stderr,"see the header\n"); return 1; }
  fprintf(stderr,"%s: %zu cases, %s\n",m.c_str(),T.size()-base,ok?"all closed":"NOT closed"); return !ok; }
