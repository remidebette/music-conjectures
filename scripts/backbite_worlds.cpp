// A second search for the growth of one common stretch (notes/problems/arxiv-2610.05068.md), with its
// own code for the starting pictures, the cases and the moves: it shares nothing with backbite_cases.h,
// so that backbite_check.cpp, run on its certificate, compares two programs.
//
// P is a Hamiltonian path, D a Hamiltonian cycle, A a maximal common stretch; every path linked to P has
// a crossing, and the first one cuts A. Goal: a linked path that keeps A and has fewer steps out of D, or
// a cycle that keeps A, or a crossing that cuts A nearer to the fixed end. A WORLD is a list of named
// vertices in the order of P, consecutive ones joined by an edge or by a GAP (an unknown stretch of P;
// a D-gap is a stretch of D), with some edges known to be in G, in D, or not in D. A question splits a
// world into all its cases: where a linked path has its crossing; which vertex is the next neighbour of
// a vertex in D; where the first step out of D is in a gap; whether a step is in D. The world whose
// proof looks cheapest is opened first (DEPTH: cost of depth; ENDS: weight of the questions on the ends
// of A; GEN: how far from the first vertices questions go; KEEP: questions kept per world).
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_worlds scripts/backbite_worlds.cpp
// Use:    DEPTH=0.15 ENDS=1 GEN=1 out/backbite_worlds [threads] [most named vertices] [seconds per picture] [certificate]
//         (12 40 5: under a minute; rounds of 1, 5, 20, 60, ... seconds up to the limit)
#include <bits/stdc++.h>
#include <atomic>
#include <mutex>
#include <thread>
using namespace std; typedef uint64_t U; typedef string S;
#define B(x) (1ull<<(x))
struct World{ vector<int> ord; vector<char> kd; /*kd[i]: ord[i]-ord[i+1]: 0 edge,1 gap,2 D-gap*/ int m=0; U adj[48]={0},D[48]={0},ND[48]={0}; int aL=-1,aR=-1; char gen[48]={0}; /* 0 start or crossing, 1 step out of D next to such a vertex, 2 further */ int side=0,cut=-1; /* the first crossing cuts A next to the vertex cut; its part from aL (side 0) or aR (1) to cut is shortest */
  int nw(){ return m++; }
  void G(int x,int y){ if(x!=y){adj[x]|=B(y);adj[y]|=B(x);} }
  void d(int x,int y){ D[x]|=B(y);D[y]|=B(x);G(x,y); }
  void nd(int x,int y){ ND[x]|=B(y);ND[y]|=B(x); }
  int pos(int x)const{ for(size_t i=0;i<ord.size();i++)if(ord[i]==x)return i; return -1; }
  int dgaps(int x)const{ int i=pos(x),c=0; if(i>0&&kd[i-1]==2)c++; if(i+1<(int)ord.size()&&kd[i]==2)c++; return c; }
  int deg(int x)const{ return __builtin_popcountll(D[x])+dgaps(x); }
  bool isD(int x,int y)const{return D[x]>>y&1;}
  bool isND(int x,int y)const{ if(isD(x,y))return false; return (ND[x]>>y&1)||deg(x)>=2||deg(y)>=2; }
  bool consistent()const{ for(int x=0;x<m;x++){ if(deg(x)>2)return false; if(D[x]&ND[x])return false; }
    // cycles of D
    vector<int> f(m); iota(f.begin(),f.end(),0); function<int(int)> r=[&](int x){return f[x]==x?x:f[x]=r(f[x]);}; int comps=m; bool cyc=false; auto un=[&](int a,int b){a=r(a);b=r(b);if(a==b)cyc=true;else{f[a]=b;comps--;}};
    for(size_t i=0;i+1<ord.size();i++)if(kd[i]==2)un(ord[i],ord[i+1]); for(int x=0;x<m;x++)for(int y=x+1;y<m;y++)if(isD(x,y))un(x,y); return !cyc||comps==1; }
  // split gap i, inserting names; returns
};
struct Ctx{ long nodes=0; double tend=0; bool timeout=false; double end=0; };
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
static bool closure(const World&w,vector<S>&o,size_t cap=3000){ // true if goal reached
  int m=w.m; vector<U> hard(m,0),dk(w.D,w.D+m); vector<int> dg(m); U ndm[48]; for(int x=0;x<m;x++)dg[x]=w.deg(x); for(int x=0;x<m;x++){ndm[x]=0;for(int y=0;y<m;y++)if(y!=x&&!(dk[x]>>y&1)&&((w.ND[x]>>y&1)||dg[x]>=2||dg[y]>=2))ndm[x]|=B(y);}
  int pl=w.pos(w.aL),pr=w.pos(w.aR); U ak[48]={0}; U pe[48]={0};
  for(int i=0;i+1<m;i++){ int a=w.ord[i],b=w.ord[i+1]; if(w.kd[i]){hard[a]|=B(b);hard[b]|=B(a);} pe[a]|=B(b);pe[b]|=B(a); if(i>=pl&&i<pr){ak[a]|=B(b);ak[b]|=B(a);} }
  U gl=0,gr=0; // D neighbours of the ends of A out of A
  gl=dk[w.aL]&~ak[w.aL]; gr=dk[w.aR]&~ak[w.aR]; if(pl==pr){} 
  unordered_set<S> se; S p(m,0); for(int i=0;i<m;i++)p[i]=w.ord[i]; auto nf=[&](const S&p){return p[0]<p[m-1]?p:S(p.rbegin(),p.rend());}; o.clear(); p=nf(p); se.insert(p);o.push_back(p);
  int natot=pr-pl; int pc=w.pos(w.cut),c0=w.side?pc:pl,c1=w.side?pr:pc; if(c0>c1)swap(c0,c1); U cu[48]={0}; for(int i=c0;i<c1;i++)if(!w.kd[i]){int a=w.ord[i],b=w.ord[i+1];cu[a]|=B(b);cu[b]|=B(a);}
  // when A is one vertex, joints in the path at it are what matters: goal is any D edge at it
  for(size_t h=0;h<o.size();h++){ S p=o[h]; int gain=0,na=0; bool ext=false; U rem[48]; memcpy(rem,pe,sizeof(U)*m); for(int i=0;i+1<m;i++){ int a=p[i],b=p[i+1]; if(pe[a]>>b&1){rem[a]&=~B(b);rem[b]&=~B(a);} else if(!(dk[a]>>b&1))gain--; if(ak[a]>>b&1)na++; if((a==w.aL&&(gl>>b&1))||(b==w.aL&&(gl>>a&1))||(a==w.aR&&(gr>>b&1))||(b==w.aR&&(gr>>a&1)))ext=true; }
    if(na==natot){ if(ext||(w.adj[(int)p[0]]>>p[m-1]&1))return true; for(int a=0;a<m;a++){ U r=rem[a]&ndm[a]; gain+=0; for(;r;r&=r-1){int b=__builtin_ctzll(r); if(b>a)gain++;} } if(gain>0)return true;
      if(gain==0){ U s=w.adj[(int)p[0]],t=w.adj[(int)p[m-1]]; for(int i=1;i+2<m;i++)if((cu[(int)p[i]]>>p[i+1]&1)&&(s>>p[i+1]&1)&&(t>>p[i]&1))return true; } }
    if(o.size()>cap)continue;
    for(int r=0;r<2;r++){ U a=w.adj[(int)p[0]]; for(int j=2;j<m;j++) if(a>>p[j]&1){ if(hard[(int)p[j]]>>p[j-1]&1)continue; S q=p; reverse(q.begin(),q.begin()+j); q=nf(q); if(se.insert(q).second)o.push_back(q);} reverse(p.begin(),p.end()); } }
  return false; }
typedef vector<World> Cases;
// replace gap i of w by names; left piece present if L, right piece if R; mid = list of kinds. Returns new ids of mid ends
static void splitgap(World&w,int i,bool L,bool R,int&x,int&y,char kl,char kr){ // [g..x] | [y..g'], x|y an edge; L: x new, R: y new
  int g=w.ord[i],h=w.ord[i+1]; x=L?w.nw():g; y=R?w.nw():h; vector<int> in; vector<char> k; if(L){in.push_back(x);k.push_back(kl);} k.push_back(0); if(R){in.push_back(y);k.push_back(kr);} w.ord.insert(w.ord.begin()+i+1,in.begin(),in.end()); w.kd.erase(w.kd.begin()+i); w.kd.insert(w.kd.begin()+i,k.begin(),k.end()); w.G(x,y); }
static void crossing(const World&w,const S&q,Cases&c){ int u=q[0],t=q[w.m-1]; c.clear(); for(int j=0;j+1<w.m;j++){ int a=q[j],b=q[j+1]; int i=min(w.pos(a),w.pos(b)); bool pcons=abs(w.pos(a)-w.pos(b))==1; int k=pcons?w.kd[i]:0; if(!k){ World v=w; v.gen[a]=v.gen[b]=0; v.G(u,b); v.G(t,a); c.push_back(v); } else for(int e=0;e<4;e++){ World v=w; int x,y; splitgap(v,i,e&1,e&2,x,y,k,k); if(k==2)v.d(x,y); int fa,fb; if(w.ord[i]==a){fa=x;fb=y;}else{fa=y;fb=x;} v.gen[fa]=v.gen[fb]=0; v.G(u,fb); v.G(t,fa); if(v.consistent())c.push_back(v); } } }
static void dquery(const World&w,int u,Cases&c){ c.clear(); for(int x=0;x<w.m;x++) if(x!=u&&!w.isD(u,x)&&!w.isND(u,x)&&w.deg(x)<2){ int pu=w.pos(u),px=w.pos(x),lo=min(pu,px); if(abs(pu-px)==1&&w.kd[lo]==1){ /* the gap is empty, or has a first vertex */ World v=w; v.kd[lo]=0; v.d(u,x); if(v.consistent())c.push_back(v); v=w; int l=v.nw(); v.gen[l]=2; v.ord.insert(v.ord.begin()+lo+1,l); v.kd.insert(v.kd.begin()+(pu<px?lo:lo+1),0); v.G(u,l); v.d(u,x); if(v.consistent())c.push_back(v); continue; } World v=w; v.d(u,x); if(v.consistent())c.push_back(v); }
  for(int i=0;i+1<w.m;i++) if(w.kd[i]==1) for(int e=0;e<4;e++){ World v=w; int g=v.ord[i],h=v.ord[i+1]; int l=(e&1)?v.nw():g,x=v.nw(),r=(e&2)?v.nw():h; vector<int> in; vector<char> k; if(e&1){in.push_back(l);k.push_back(1);} k.push_back(0); in.push_back(x); k.push_back(0); if(e&2){in.push_back(r);k.push_back(1);} v.ord.insert(v.ord.begin()+i+1,in.begin(),in.end()); v.kd.erase(v.kd.begin()+i); v.kd.insert(v.kd.begin()+i,k.begin(),k.end()); v.gen[x]=2; if(e&1)v.gen[l]=2; if(e&2)v.gen[r]=2; v.G(l,x);v.G(x,r); v.d(u,x); if(v.consistent())c.push_back(v); } }
static void jquery(const World&w,int i,bool fromLeft,Cases&c){ c.clear(); { World v=w; v.kd[i]=2; if(v.consistent())c.push_back(v);} for(int e=0;e<4;e++){ World v=w; int x,y; splitgap(v,i,e&1,e&2,x,y,fromLeft?2:1,fromLeft?1:2); if(e&1)v.gen[x]=1; if(e&2)v.gen[y]=1; v.nd(x,y); if(v.consistent())c.push_back(v);} }
static void equery(const World&w,int i,Cases&c){ c.clear(); int a=w.ord[i],b=w.ord[i+1]; World v=w; v.d(a,b); if(v.consistent())c.push_back(v); v=w; v.nd(a,b); c.push_back(v); }
static bool hasCross(const World&w,const S&q){ U s=w.adj[(int)q[0]],t=w.adj[(int)q[w.m-1]]; if(s>>q[w.m-1]&1)return true; for(int j=0;j+1<w.m;j++){ int a=q[j],b=q[j+1]; int pa=w.pos(a),pb=w.pos(b); if(abs(pa-pb)==1&&w.kd[min(pa,pb)])continue; if((j==0||(s>>b&1))&&(j+2==w.m||(t>>a&1)))return true; } return false; }

// a world relabelled along P and packed in a string: canonical, and small enough to keep
static S pack(const World&w,bool rev){ int m=w.m; vector<int> id(m); for(int i=0;i<m;i++)id[w.ord[i]]=rev?m-1-i:i; S s; s+=(char)m; int l=id[w.aL],r=id[w.aR]; s+=(char)min(l,r); s+=(char)max(l,r); s+=(char)(rev?1-w.side:w.side); s+=(char)id[w.cut]; for(int i=0;i+1<m;i++)s+=w.kd[rev?m-2-i:i];
  vector<S> e; for(int x=0;x<m;x++)for(U r=w.adj[x]|w.ND[x];r;r&=r-1){ int y=__builtin_ctzll(r); int a=id[x],b=id[y]; if(a>b)continue; int f=(w.adj[x]>>y&1)|(w.isD(x,y)?2:0)|((w.ND[x]>>y&1)?4:0); if((f&4)&&!(f&1)&&w.deg(x)>=2)continue; if(b==a+1&&f==1)continue; e.push_back(S{(char)a,(char)b,(char)f}); } sort(e.begin(),e.end()); for(auto&t:e)s+=t; return s; }
static S gens(const World&w,bool rev){ S s; for(int i=0;i<w.m;i++)s+=w.gen[w.ord[rev?w.m-1-i:i]]; return s; }
static pair<S,S> packg(const World&w){ return min(make_pair(pack(w,false),gens(w,false)),make_pair(pack(w,true),gens(w,true))); }
static S packc(const World&w){ return min(pack(w,false),pack(w,true)); }
static World unpack(const S&s){ World w; int m=s[0]; w.m=m; w.ord.resize(m); iota(w.ord.begin(),w.ord.end(),0); w.aL=s[1]; w.aR=s[2]; w.side=s[3]; w.cut=s[4]; for(int i=0;i+1<m;i++){w.kd.push_back(s[5+i]); if(!w.kd[i])w.G(i,i+1);} for(size_t j=5+m-1;j+2<s.size();j+=3){ int a=s[j],b=s[j+1],f=s[j+2]; if(f&1)w.G(a,b); if(f&2)w.d(a,b); if(f&4)w.nd(a,b);} return w; }
static unordered_map<S,pair<long,string>> proved; static long stamp=0; static mutex pmu; static int MAXM=36,GEN=1; static size_t KEEP=20;
static bool known(const S&s){ lock_guard<mutex> g(pmu); return proved.count(s); }
static const double INF=1e18; static double DEPTH=0.5,ENDS=0.3;
struct Node{ string how; S w,g; double pn; bool exp=false; int depth; struct Qn{ string nm; double pn; vector<Node*> ch; double wt=1; void sum(){pn=0;for(auto*c:ch)pn+=c->pn;pn*=wt;} }; vector<Qn> q; };
static void expand(Node*nd,Ctx&cx){ cx.nodes++; nd->exp=true; World w=unpack(nd->w); string endL="next "+to_string(w.aL),endR="next "+to_string(w.aR); for(int i=0;i<w.m;i++)w.gen[i]=nd->g[i]; vector<S> o; if(closure(w,o)){nd->pn=0;nd->how="moves";return;} if(w.m>MAXM){nd->pn=INF;return;}
  struct Q{double sc;vector<pair<S,S>> un;string nm;}; vector<Q> qs; vector<S> tmp; bool done=false; auto add=[&](Cases&c,const string&nm,double pen){ Q q; q.nm=nm; for(auto&v:c)if(!closure(v,tmp,400)){ auto k=packg(v); if(!known(k.first))q.un.push_back(k);} sort(q.un.begin(),q.un.end()); q.un.erase(unique(q.un.begin(),q.un.end()),q.un.end()); q.sc=q.un.size()+pen; if(q.un.empty()&&!done){done=true;nd->how=nm;} qs.push_back(move(q)); }; Cases c;
  for(int i=0;i+1<w.m&&!done;i++){ if(w.kd[i]==1){ for(int s=0;s<2;s++)if(w.gen[w.ord[i+s]]<GEN){ jquery(w,i,s==0,c); add(c,"gap "+to_string(i)+(s==0?" L":" R"),0.5); } } else if(w.kd[i]==0&&!w.isD(w.ord[i],w.ord[i+1])&&!w.isND(w.ord[i],w.ord[i+1])){ equery(w,i,c); add(c,"edge "+to_string(i),0.3); } }
  for(int u=0;u<w.m&&!done;u++) if(w.deg(u)<2&&w.gen[u]<=GEN){ dquery(w,u,c); add(c,"next "+to_string(u),0.1); }
  vector<pair<int,int>> pr; for(size_t i=0;i<o.size()&&i<600;i++) if(!hasCross(w,o[i])){ int bad=0; for(int j=0;j+1<w.m;j++)bad+=abs(w.pos(o[i][j])-w.pos(o[i][j+1]))!=1; pr.push_back({bad,(int)i}); } sort(pr.begin(),pr.end()); if(pr.size()>30)pr.resize(30);
  for(auto[b,i]:pr){ if(done)break; crossing(w,o[i],c); { string nm="cross"; for(char ch:o[i])nm+=" "+to_string((int)ch); add(c,nm,0.0); } }
  if(done){nd->pn=0;return;} stable_sort(qs.begin(),qs.end(),[](const Q&a,const Q&b){return a.sc<b.sc;}); for(size_t i=KEEP,k=KEEP;i<qs.size();i++)if(qs[i].nm==endL||qs[i].nm==endR)swap(qs[k>0?--k:0],qs[i]); if(qs.size()>KEEP)qs.resize(KEEP);
  nd->pn=INF; for(auto&q:qs){ Node::Qn n; n.nm=q.nm; n.pn=0; for(auto&k:q.un){ Node*x=new Node; x->w=k.first; x->g=k.second; x->depth=nd->depth+1; x->pn=1+x->depth*DEPTH; n.ch.push_back(x);} if(n.nm==endL||n.nm==endR)n.wt=ENDS; n.sum(); nd->pn=min(nd->pn,n.pn); nd->q.push_back(move(n)); } }
static void freeN(Node*n){ for(auto&q:n->q)for(auto*c:q.ch)freeN(c); delete n; }
static void prunedone(Node*n){ if(n->how.empty())for(auto&q:n->q)if(q.pn==0){n->how=q.nm;break;} for(auto&q:n->q)for(auto*c:q.ch)freeN(c); n->q.clear(); n->q.shrink_to_fit(); lock_guard<mutex> g(pmu); proved.emplace(n->w,make_pair(stamp++,n->how)); }
static bool pns(const World&r,Ctx&cx){ Node*root=new Node; { auto k=packg(r); root->w=k.first; root->g=k.second; } root->depth=0; root->pn=1; while(root->pn>0&&root->pn<INF/2){ if(now()>cx.tend){cx.timeout=true;break;} vector<Node*> path; Node*n=root; while(n->exp){ path.push_back(n); int b=-1; for(size_t i=0;i<n->q.size();i++)if(b<0||n->q[i].pn<n->q[b].pn)b=i; Node*h=nullptr; for(auto*c:n->q[b].ch)if(c->pn>0&&(!h||c->pn>h->pn))h=c; n=h; }
    path.push_back(n); if(known(n->w)){n->pn=0;n->exp=true;} else { expand(n,cx); if(n->pn==0)prunedone(n);} 
    for(int i=(int)path.size()-2;i>=0;i--){ Node*x=path[i]; x->pn=INF; for(auto&q:x->q){ q.sum(); x->pn=min(x->pn,q.pn);} if(x->pn==0)prunedone(x); } }
  bool ok=root->pn==0; cx.end=root->pn; freeN(root); return ok; }
static string show(const World&w){ ostringstream s; for(int i=0;i<w.m;i++){ int x=w.ord[i]; if(x==w.aL)s<<"["; s<<x; if(x==w.aR)s<<"]"; if(i+1<w.m)s<<(w.kd[i]==0?(w.isD(x,w.ord[i+1])?"=":w.isND(x,w.ord[i+1])?"|":"-"):w.kd[i]==1?"..":"=="); } s<<" cut "<<w.cut<<(w.side?"R":"L")<<" D:"; for(int x=0;x<w.m;x++)for(int y=x+1;y<w.m;y++)if(w.isD(x,y)&&abs(w.pos(x)-w.pos(y))!=1)s<<" "<<x<<"~"<<y; return s.str(); }
int main(int ac,char**av){ int T=ac>1?atoi(av[1]):8,Dp=ac>2?atoi(av[2]):36; MAXM=Dp; double secs=ac>3?atof(av[3]):60; map<string,World> roots;
  // roots: P has the fewest steps out of D among the linked paths that keep A = [l,r]. Its ends 0 and n-1
  // have neighbours y>=2 and z<=n-3 in D, the steps (y-1,y) and (z,z+1) are in D, and 0,n-1 is not.
  // At most 12 vertices are named, so n<=24 shows every order, coincidence and adjacency of them.
  for(int n=4;n<=24;n++)for(int y=2;y<n;y++)for(int z=0;z<=n-3;z++)for(int l=0;l<n;l++)for(int r=l;r<n;r++)for(int st=0;st<4;st++){ if(y==n-1||z==0||(l==0&&r==n-1))continue; map<int,int> f; bool ok=true; auto put=[&](int x,int e){ auto it=f.find(x); if(it==f.end())f[x]=e; else if(it->second!=e)ok=false; };
    put(y-1,1);put(z,1); for(int x=l;x<r;x++)if(f.count(x)||x==y||x==z-1)put(x,1); if(l)put(l-1,0); if(r<n-1)put(r,0); if(!f.count(y))f[y]=st&1; else if(st&1)continue; if(!f.count(z-1))f[z-1]=st>>1; else if(st&2)continue; if(!ok)continue;
    set<int> nm={0,n-1,y-1,y,y+1,z-1,z,z+1,l,r}; if(l)nm.insert(l-1); if(r+1<n)nm.insert(r+1); vector<int> v(nm.begin(),nm.end()); bool small=true; for(size_t i=0;i+1<v.size();i++)small&=v[i+1]-v[i]<=2; if(!small)continue; World w; map<int,int> id; for(int x:v){id[x]=w.nw();w.ord.push_back(id[x]);}
    for(size_t i=0;i+1<v.size();i++){ int x=v[i],e=v[i+1]; if(e==x+1&&f.count(x)){ w.kd.push_back(0); w.G(id[x],id[e]); if(f[x])w.d(id[x],id[e]); else w.nd(id[x],id[e]); } else w.kd.push_back(x>=l&&e<=r?2:1); }
    w.d(id[0],id[y]); w.d(id[n-1],id[z]); w.nd(id[0],id[n-1]); w.aL=id[l]; w.aR=id[r]; if(w.consistent()){ int a=w.pos(w.aL),b=w.pos(w.aR); for(int i=a;i<b;i++)for(int e=0;e<4;e++){ World v=w; int x=w.ord[i],y=w.ord[i+1]; if(w.kd[i])splitgap(v,i,e&1,e&2,x,y,2,2); else if(e)continue; v.d(x,y); v.G(v.ord[0],y); v.G(v.ord[v.m-1],x); if(v.consistent())for(v.side=0;v.side<2;v.side++){ v.cut=v.side?y:x; roots.emplace(show(v),v); } } } }
  // drop the mirror images
  vector<pair<string,World>> rs; { set<S> sn; for(auto&[s,w]:roots) if(sn.insert(packc(w)).second)rs.push_back({s,w}); }
  if(getenv("GEN"))GEN=atoi(getenv("GEN")); if(getenv("DEPTH"))DEPTH=atof(getenv("DEPTH")); if(getenv("ENDS"))ENDS=atof(getenv("ENDS")); if(getenv("KEEP"))KEEP=atoi(getenv("KEEP")); printf("starting worlds %zu\n",rs.size()); vector<char> done(rs.size(),0); auto learn=[&](size_t i){ { lock_guard<mutex> g(pmu); proved.emplace(packc(rs[i].second),make_pair(stamp++,string("moves"))); } done[i]=1; };
  // rounds of growing time
  mutex mu; int ok=0; for(size_t i=0;i<rs.size();i++){ vector<S> o; if(closure(rs[i].second,o)){ learn(i); ok++; } } printf("closed at once %d\n",ok); fflush(stdout);
  for(double lim:{1.0,5.0,20.0,60.0,200.0,600.0,1800.0}){ if(lim>secs)break; atomic<size_t> nx{0}; vector<thread> th; for(int t=0;t<T;t++)th.emplace_back([&]{ for(size_t i;(i=nx++)<rs.size();)if(!done[i]){ Ctx cx; cx.tend=now()+lim; double t0=now(); bool r=pns(rs[i].second,cx); lock_guard<mutex> g(mu); if(r){ learn(i); ok++; } printf("%s %s nodes=%ld %.1fs left=%.1f\n",r?"closed":cx.timeout?"timeout":"open",rs[i].first.c_str(),cx.nodes,now()-t0,cx.end); fflush(stdout); } }); for(auto&x:th)x.join(); printf("after rounds of %.0f s: closed %d of %zu\n",lim,ok,rs.size()); fflush(stdout); if(ok==(int)rs.size())break; }
  if(ac>4){ FILE*f=fopen(av[4],"w"); auto hex=[&](const S&s){ string h; char b[3]; for(unsigned char ch:s){snprintf(b,3,"%02x",ch);h+=b;} return h; }; for(auto&[s,w]:rs)fprintf(f,"root %s\n",hex(packc(w)).c_str()); vector<pair<long,S>> v; for(auto&[k,p]:proved)v.push_back({p.first,k}); sort(v.begin(),v.end()); for(auto&[t,k]:v)fprintf(f,"%s %s\n",hex(k).c_str(),proved[k].second.c_str()); fclose(f); } }
