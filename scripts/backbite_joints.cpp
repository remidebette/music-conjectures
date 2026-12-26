// The step of the induction on the number of joints, for a given number of joints and stretches of ANY length
// (notes/problems/arxiv-2610.05068.md, "Two steps may be exchanged"). A computation, not a Lean proof.
//
// D is a Hamiltonian cycle, P a Hamiltonian path with J = m - 1 steps out of D (joints), so P is m stretches of D in some
// order and direction. Vertices are named when needed; a run ('=' in the output) stands for zero or more unnamed vertices
// between two names, joined by common steps. Known edges: P, D, and the crossings obtained so far.
// Allowed moves (J - 1 joints are never too many, by induction): between Hamiltonian paths at most J - 2 steps apart, and
// between a path and any opening of a Hamiltonian cycle that contains all its steps but at most J - 1.
// Won: a path with fewer joints; with ORD=1 also one with as many joints whose stretch lengths, sorted, are
// lexicographically larger (P is taken with the largest list, `Backbite.LoopsLinked.succ_of_measure`).
// Questions: the crossing of a reachable path (every place is a case), or the vertex next to a name inside a run.
//
// Output: the shapes excluded (two stretches merge), closed with no question, and then one line for each other shape:
// order and direction of the stretches (. for one vertex; with ORD=1, "o" and the stretches by decreasing length).
//
// Build:  g++ -w -O3 -march=native -std=c++20 -pthread -o out/backbite_joints scripts/backbite_joints.cpp
// Use:    TM=<seconds> UP=1 CRS=20 NT=<threads> [ORD=1] out/backbite_joints depth tries budget m
//         ORD=1 TM=100 UP=1 CRS=20 NT=24 out/backbite_joints 14 4 80 5     (4 joints, 888 shapes, seconds)
//         TM=100 UP=1 CRS=30 NT=24 out/backbite_joints 14 20 800 6         (5 joints; 7 for 6 joints)
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;typedef unsigned long long U;const int NM=48;
struct S{int m=0;array<signed char,NM> v{},k{};};
struct Wd{int n=0,gid=10,rid=60;S w;array<U,NM> d{},b{},nd{},r{};int no=0;signed char ol[8],oh[8];};static inline bool runk(int k){return k>=60;} // d: D-edges known (common steps too); b: other known edges (joints of W, crossing edges)
static U hs(const S&s,bool r){U h=s.m;for(int i=0;i<s.m;i++){int v=r?s.v[s.m-1-i]:s.v[i];h=(h^(U)(v+1))*0x9E3779B97F4A7C15ull;h^=h>>31;if(i+1<s.m){int k=r?s.k[s.m-2-i]:s.k[i];h=(h^(U)(k+64))*0xBF58476D1CE4E5B9ull;h^=h>>29;}}return h;}
static U hk(const S&s){U a=hs(s,0),b=hs(s,1);return a<b?a*3+b:b*3+a;}
static void rv(S&s,int j){reverse(s.v.begin(),s.v.begin()+j);if(j>1)reverse(s.k.begin(),s.k.begin()+j-1);}
static int val(const Wd&w,const S&s){int c=0;for(int i=0;i+1<s.m;i++)if(s.k[i]==1&&!(w.d[s.v[i]]>>s.v[i+1]&1))c++;return c;}
static const int PM[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

typedef unsigned __int128 B;static inline int pc(B x){return __builtin_popcountll((U)x)+__builtin_popcountll((U)(x>>64));}
static int JM=getenv("JMIN")?atoi(getenv("JMIN")):4;static int HC=getenv("HC")?atoi(getenv("HC")):1500;
// All Hamiltonian paths and cycles of the known graph (gaps and runs are forced links), then the class of W:
// path-path <= JM-2 steps apart, path-cycle: path has <= JM-1 steps out of the cycle. Truncating the lists is sound.
// same number of joints, but the stretches (in decreasing length order) lexicographically longer
static bool better(const Wd&w,const S&s){if(!w.no)return false;signed char ps[NM];for(int i=0;i<s.m;i++)ps[s.v[i]]=i;U en=0;for(int i=0;i<w.no;i++)en|=1ull<<w.ol[i]|1ull<<w.oh[i];
 auto jn=[&](int i){return s.k[i]==1?!(w.d[s.v[i]]>>s.v[i+1]&1):!runk(s.k[i]);};
 for(int o=0;o<w.no;o++){int a=ps[w.ol[o]],b=ps[w.oh[o]];if(a>b)swap(a,b);U me=1ull<<w.ol[o]|1ull<<w.oh[o];for(int i=a;i<b;i++){if(jn(i))return false;if(i>a&&(en&~me)>>s.v[i]&1)return false;}if((a>0&&!jn(a-1))||(b+1<s.m&&!jn(b)))return true;}return false;}
static bool win(const Wd&w,vector<S>&K,size_t cap){K.clear();int n=w.n,v0=val(w,w.w);array<U,NM> ad;for(int i=0;i<n;i++)ad[i]=w.d[i]|w.b[i];
 static thread_local signed char id[NM][NM];int ne=0;B D=0;for(int i=0;i<n;i++)for(U z=ad[i]>>i>>1<<i<<1;z;z&=z-1){int j=__builtin_ctzll(z);if(ne>127)return false;id[i][j]=id[j][i]=ne;if(w.d[i]>>j&1)D|=(B)1<<ne;ne++;}
 signed char gv[NM][2],gk[NM][2];memset(gv,-1,sizeof gv);for(int i=0;i+1<w.w.m;i++)if(w.w.k[i]!=1){int x=w.w.v[i],y=w.w.v[i+1];int c=gv[x][0]>=0;gv[x][c]=y;gk[x][c]=w.w.k[i];c=gv[y][0]>=0;gv[y][c]=x;gk[y][c]=w.w.k[i];}
 B W=0;for(int i=0;i+1<w.w.m;i++)if(w.w.k[i]==1)W|=(B)1<<id[w.w.v[i]][w.w.v[i+1]];
 static thread_local vector<pair<B,S>> H;static thread_local vector<B> C;H.clear();C.clear();S p;p.m=n;long cnt=0;bool won=false;
 auto isg=[&](int x,int y){return gv[x][0]==y||gv[x][1]==y;};
 auto go=[&](auto&&self,int st,int x,U us,B es,int l,int vl)->void{if(won||++cnt>60000)return;p.v[l-1]=x;int pr=l>1?p.v[l-2]:-1;bool prg=l>1&&p.k[l-2]!=1;int nd=-1;for(int z=0;z<2;z++)if(gv[x][z]>=0&&!(prg&&gv[x][z]==pr&&gk[x][z]==p.k[l-2])){if(nd>=0&&l>1)return;if(nd>=0)return;nd=z;}
  if(l==n){if(nd>=0)return;if(x>st&&(int)H.size()<HC){if(vl<=v0&&pc(W&~es)<=JM-2&&(vl<v0||better(w,p))){won=true;return;}H.push_back({es,p});}
   if((ad[st]>>x&1)&&!isg(st,x)&&(int)C.size()<HC)C.push_back(es|(B)1<<id[st][x]);return;}
  if(nd>=0){int y=gv[x][nd];if(us>>y&1)return;p.k[l-1]=gk[x][nd];self(self,st,y,us|1ull<<y,es,l+1,vl);return;}
  for(U z=ad[x]&~us;z;z&=z-1){int y=__builtin_ctzll(z);if(isg(x,y))continue;int nv=vl+((w.d[x]>>y&1)?0:1);if(nv>v0+2)continue;p.k[l-1]=1;self(self,st,y,us|1ull<<y,es|(B)1<<id[x][y],l+1,nv);}};
 p.k.fill(0);for(int i=0;i<n&&!won;i++){cnt=0;go(go,i,i,1ull<<i,0,1,0);}if(won)return true;
 // cycles without joints of W's kind: closing links through a gap are left out (sound)
 sort(C.begin(),C.end());C.erase(unique(C.begin(),C.end()),C.end());vector<char> sh(H.size()),sc(C.size());vector<B> q{W};K.push_back(w.w);for(size_t h=0;h<q.size();h++){B x=q[h];
  auto add=[&](size_t i)->bool{sh[i]=1;if(H[i].first==W)return false;q.push_back(H[i].first);if(K.size()<cap)K.push_back(H[i].second);int q_=pc(H[i].first&~D);return q_<v0||(q_==v0&&better(w,H[i].second));};
  for(size_t i=0;i<H.size();i++)if(!sh[i]&&pc(H[i].first&~x)<=JM-2)if(add(i))return true;
  for(size_t z=0;z<C.size();z++)if(!sc[z]&&pc(x&~C[z])<=JM-1){sc[z]=1;if(pc(C[z]&~D)<=v0&&(C[z]&~D))return true;for(size_t i=0;i<H.size();i++)if(!sh[i]&&pc(H[i].first&~C[z])<=JM-1)if(add(i))return true;}}
 return false;}
static int pos(const S&s,int v){int j=0;while(s.v[j]!=v)j++;return j;}
static void ins(S&s,int g,int z,int kl,int kr){for(int i=s.m;i>g+1;i--)s.v[i]=s.v[i-1];for(int i=s.m-1;i>g;i--)s.k[i]=s.k[i-1];s.v[g+1]=z;s.k[g]=kl;s.k[g+1]=kr;s.m++;}
static int deg(const Wd&w,int v){return __builtin_popcountll(w.d[v])+__builtin_popcountll(w.r[v]);}
static bool gaps(const Wd&w){for(int i=0;i+1<w.w.m;i++)if(w.w.k[i]!=1&&!runk(w.w.k[i]))return true;return false;}
static bool addD(Wd&w,int a,int b,bool run=false){if(!run&&(w.d[a]>>b&1))return true;if(!run&&(w.r[a]>>b&1))return false;if(run&&(w.d[a]>>b&1))return false;if((w.nd[a]>>b&1)||deg(w,a)>1||deg(w,b)>1)return false;/* cycle? */int p=-1,c=a,l=1;while(true){int nx=-1;for(U z=w.d[c]|w.r[c];z;z&=z-1){int u=__builtin_ctzll(z);if(u!=p)nx=u;if(u!=p&&c==a)break;}if(nx<0)break;p=c;c=nx;l++;if(c==b){if(l<w.n)return false;for(int i=0;i+1<w.w.m;i++)if(w.w.k[i]!=1&&!runk(w.w.k[i])){int x=w.w.v[i],y=w.w.v[i+1];if((w.d[x]>>y&1)||(x==a&&y==b)||(x==b&&y==a))return false;w.w.k[i]=1;w.b[x]|=1ull<<y;w.b[y]|=1ull<<x;}break;}}
 auto&t=run?w.r:w.d;t[a]|=1ull<<b;t[b]|=1ull<<a;return true;}
static bool okw(const Wd&w){if(gaps(w))return true;return val(w,w.w)>=JM;}
static void ed(array<U,NM>&x,int a,int b){if(a!=b){x[a]|=1ull<<b;x[b]|=1ull<<a;}}
// set the step after position i of W (a gap g): results: adjacent (common/joint) or a new vertex next to side sd (common/joint)
struct Q{int t=0,a=0,b=0;S p;}; // 0: what is next to v in gap at link a, side b; 1: missing D-neighbour of a; 2: crossing of p
static bool lk(Wd&x,int a,int b,int ty){if(ty){if(!addD(x,a,b))return false;}else{if(x.d[a]>>b&1)return false;ed(x.b,a,b);ed(x.nd,a,b);}return true;}
static const bool full(const Wd&w){return w.n>=NM-3;}
static void kids(const Wd&w,const Q&q,vector<Wd>&r){r.clear();const S&s=w.w;
 if(q.t==0&&runk(s.k[q.a])){int i=q.a,u=s.v[i],v=s.v[i+1];Wd x=w;x.w.k[i]=1;x.r[u]&=~(1ull<<v);x.r[v]&=~(1ull<<u);Wd y=x;if(addD(x,u,v))r.push_back(x);int z=y.n++,g=y.rid++;if(q.b==0){ins(y.w,i,z,1,g);if(addD(y,u,z)&&addD(y,z,v,true))r.push_back(y);}else{ins(y.w,i,z,g,1);if(addD(y,z,v)&&addD(y,u,z,true))r.push_back(y);}return;}
 if(q.t==4){int i=q.a,u=s.v[i],v=s.v[i+1];{Wd x=w;x.w.k[i]=x.rid++;if(addD(x,u,v,true)&&okw(x))r.push_back(x);}
  for(int o=0;o<4;o++){Wd x=w;int L=u,Rr=v;/* near side = q.b==0: left */if(q.b==0){int a=u,b=v;if(o&1)a=x.n++;if(o&2)b=x.n++;if(o==0)x.w.k[i]=1;else if(o==1)ins(x.w,i,a,x.rid++,1);else if(o==2)ins(x.w,i,b,1,x.gid++);else{int g1=x.rid++,g2=x.gid++;ins(x.w,i,a,g1,1);ins(x.w,i+1,b,1,g2);}if((o&1)&&!addD(x,u,a,true))continue;if(!lk(x,a,b,0)||!okw(x))continue;r.push_back(x);}
   else{int a=v,b=u;if(o&1)a=x.n++;if(o&2)b=x.n++;if(o==0)x.w.k[i]=1;else if(o==1)ins(x.w,i,a,1,x.rid++);else if(o==2)ins(x.w,i,b,x.gid++,1);else{int g1=x.rid++,g2=x.gid++;ins(x.w,i,b,g2,1);ins(x.w,i+1,a,1,g1);}if((o&1)&&!addD(x,v,a,true))continue;if(!lk(x,a,b,0)||!okw(x))continue;r.push_back(x);}}return;}
 if(q.t==0){int i=q.a;for(int ty=0;ty<2;ty++){Wd x=w;x.w.k[i]=1;if(lk(x,s.v[i],s.v[i+1],ty)&&okw(x))r.push_back(x);Wd y=w;int z=y.n++,g=y.gid++;if(q.b==0){ins(y.w,i,z,1,g);if(lk(y,s.v[i],z,ty))r.push_back(y);}else{ins(y.w,i,z,g,1);if(lk(y,s.v[i+1],z,ty))r.push_back(y);}}return;}
 if(q.t==1){int v=q.a;for(int u=0;u<w.n;u++)if(u!=v&&!(w.d[v]>>u&1)){int i=pos(s,u),j=pos(s,v);if(abs(i-j)==1)continue;/* sides of v are known */Wd x=w;if(addD(x,v,u)&&okw(x))r.push_back(x);}for(int i=0;i+1<s.m;i++)if(s.k[i]!=1&&!runk(s.k[i])){Wd x=w;int z=x.n++,g=x.gid++,h=x.gid++;ins(x.w,i,z,g,h);if(addD(x,v,z))r.push_back(x);}return;}
 const S&p=q.p;int e=p.v[0],f=p.v[p.m-1];for(int j=0;j+1<p.m;j++){int a=p.v[j],b=p.v[j+1];if(p.k[j]==1){Wd x=w;ed(x.b,e,b);ed(x.b,f,a);r.push_back(x);continue;}
  int g=0;while(s.k[g]!=p.k[j])g++;bool fw=s.v[g]==a;int L=s.v[g],R=s.v[g+1];if(runk(p.k[j])){for(int o=0;o<4;o++){Wd x=w;x.r[L]&=~(1ull<<R);x.r[R]&=~(1ull<<L);int l=L,rr=R;if(o&1)l=x.n++;if(o&2)rr=x.n++;bool ok=true;if(o==0)x.w.k[g]=1;else if(o==1)ins(x.w,g,l,x.rid++,1);else if(o==2)ins(x.w,g,rr,1,x.rid++);else{int g1=x.rid++,g2=x.rid++;ins(x.w,g,l,g1,1);ins(x.w,g+1,rr,1,g2);}if(o&1)ok=ok&&addD(x,L,l,true);if(o&2)ok=ok&&addD(x,rr,R,true);if(!ok||!addD(x,l,rr)||!okw(x))continue;int A=fw?l:rr,B=fw?rr:l;ed(x.b,e,B);ed(x.b,f,A);r.push_back(x);}continue;}
  for(int o=0;o<4;o++)for(int ty=0;ty<2;ty++){Wd x=w;int l=L,rr=R;if(o&1)l=x.n++;if(o&2)rr=x.n++;if(o==0)x.w.k[g]=1;else if(o==1)ins(x.w,g,l,x.gid++,1);else if(o==2)ins(x.w,g,rr,1,x.gid++);else{int g1=x.gid++,g2=x.gid++;ins(x.w,g,l,g1,1);ins(x.w,g+1,rr,1,g2);}if(!lk(x,l,rr,ty)||!okw(x))continue;int A=fw?l:rr,B=fw?rr:l;ed(x.b,e,B);ed(x.b,f,A);r.push_back(x);}}}
static string show(const Wd&w){string r;for(int i=0;i<w.w.m;i++){r+=to_string(w.w.v[i]);if(i+1<w.w.m)r+=w.w.k[i]==1?((w.d[w.w.v[i]]>>w.w.v[i+1]&1)?"-":"|"):runk(w.w.k[i])?"=":" .. ";}r+="   D:";for(int i=0;i<w.n;i++)for(int j=0;j<i;j++)if((w.d[i]>>j&1)&&abs(pos(w.w,i)-pos(w.w,j))!=1)r+=" "+to_string(j)+"_"+to_string(i);r+="  other:";for(int i=0;i<w.n;i++)for(int j=0;j<i;j++)if((w.b[i]>>j&1)&&abs(pos(w.w,i)-pos(w.w,j))!=1)r+=" "+to_string(j)+"_"+to_string(i);return r;}
static size_t CAP=300;static int WID=3,CRS=8;static atomic<long> nod{0};static long LIM=2000000;
struct Tr{long leaves=0,qs=0;int cr=0;};
static int STOP=getenv("STOP")?atoi(getenv("STOP")):1;static int DMAX=14;struct Run{long nodes=0,leaves=0,open=0,budget;string ex;mt19937 rg;int maxd=0;};
static double UP=getenv("UP")?atof(getenv("UP")):0.25;static double wgt(const Wd&w){/* crude difficulty: gaps and names with unknown D-neighbours */double c=1;for(int i=0;i+1<w.w.m;i++)if(w.w.k[i]!=1)c+=runk(w.w.k[i])?0.03:0.3;for(int v=0;v<w.n;v++)if(deg(w,v)<2)c+=0.1;return c;}
static void greedy(const Wd&w,int dep,Run&R,double noise,vector<Wd>*sp=0){if(!sp&&R.open)return;vector<S> K;if(win(w,K,CAP)){R.leaves++;return;}R.maxd=max(R.maxd,dep);if(dep>=DMAX||full(w)||R.nodes>=R.budget){R.open++;if(R.ex.empty())R.ex=show(w);return;}R.nodes++;
 vector<Q> qs;for(int i=0;i+1<w.w.m;i++)if(w.w.k[i]!=1){int t=runk(w.w.k[i])?0:4;if(t==4){qs.push_back({t,i,0});qs.push_back({t,i,1});}else{auto cm=[&](int j){return w.w.k[j]==1&&(w.d[w.w.v[j]]>>w.w.v[j+1]&1);};if(!(i>=1&&cm(i-1)&&(i<2||cm(i-2))))qs.push_back({0,i,0});if(!(i+2<w.w.m&&cm(i+1)&&(i+3>=w.w.m||cm(i+2))))qs.push_back({0,i,1});}}for(int v=0;v<w.n;v++)if(deg(w,v)<2){int j=pos(w.w,v);if((j==0||w.w.k[j-1]==1||runk(w.w.k[j-1]))&&(j+1==w.w.m||w.w.k[j]==1||runk(w.w.k[j])))qs.push_back({1,v});}
 int c=0;array<U,NM> ad;for(int i=0;i<NM;i++)ad[i]=w.d[i]|w.b[i];vector<int> od(K.size());iota(od.begin(),od.end(),0);if(noise>0)shuffle(od.begin(),od.end(),R.rg);for(int id:od){auto&p=K[id];if(c>=CRS)break;bool cr=false;for(int j=0;j+1<p.m;j++)if(p.k[j]==1&&(ad[p.v[0]]>>p.v[j+1]&1||p.v[0]==p.v[j+1])&&(ad[p.v[p.m-1]]>>p.v[j]&1||p.v[p.m-1]==p.v[j]))cr=true;if(!cr){Q q;q.t=2;q.p=p;qs.push_back(q);c++;}}
 double best=1e9;vector<Wd> bo,r,o;vector<S> K2;for(auto&q:qs){kids(w,q,r);o.clear();double sc=0;for(auto&x:r){if(!win(x,K2,CAP)){o.push_back(x);sc+=wgt(x);if(sc>best)break;}}sc+=noise*(R.rg()%1000)/1000.0+(q.t==0?UP:0);if(sc<best){best=sc;bo=o;if(o.empty())break;}}
 if(best>=1e9){R.open++;if(R.ex.empty())R.ex=show(w);return;}if(sp){*sp=bo;return;}for(auto&x:bo)greedy(x,dep+1,R,noise);}
static int TR=1;
// roots written as text: '-' common step, '|' joint, '=' common run (0 or more vertices), '.' gap
static Wd build(const string&L,const string&M,const string&R,bool&ok){Wd w;ok=true;string t=L+"-y"+M+"z-"+R;map<char,int> nm;int prev=-1;char sep=0;int first=-1,la=-1;vector<pair<int,int>> runs,adj;vector<int> aty;for(char c:t){if(c=='-'||c=='|'||c=='='||c=='.'){sep=c;continue;}int v=w.n++;nm[c]=v;if(prev>=0)w.w.k[w.w.m-1]=sep=='.'?w.gid++:sep=='='?w.rid++:1;w.w.v[w.w.m++]=v;if(prev>=0){if(sep=='-')ok=ok&&addD(w,prev,v);else if(sep=='=')ok=ok&&addD(w,prev,v,true);else if(sep=='|')ok=ok&&lk(w,prev,v,0);}prev=v;}
 ok=ok&&addD(w,w.w.v[0],nm['y'])&&addD(w,w.w.v[w.w.m-1],nm['z'])&&okw(w);return w;}

int main(int ac,char**av){DMAX=atoi(av[1]);TR=atoi(av[2]);LIM=atol(av[3]);int m=atoi(av[4]);if(getenv("CRS"))CRS=atoi(getenv("CRS"));JM=m-1;
 vector<int> pr(m);iota(pr.begin(),pr.end(),0);struct Rt{Wd w;string nm;};vector<Rt> rs;long imp=0,cl0=0;
 do for(int one=0;one<(1<<m);one++)for(int s=0;s<(1<<m);s++){if(s&one)continue; // by stretch label x: sign bit s>>x, single vertex one>>x
  vector<int> a(m);for(int i=0;i<m;i++)a[i]=4*pr[i]+2*(one>>pr[i]&1)+(s>>pr[i]&1);bool sm=true;for(int r=0;r<m&&sm;r++)for(int f=0;f<2;f++)for(int g=0;g<2;g++){vector<int> b(m);for(int i=0;i<m;i++){int x=a[i]/4,o=a[i]&3;if(f){x=m-1-x;if(!(o&2))o^=1;}x=(x+r)%m;int q=o;if(g&&!(o&2))q^=1;b[g?m-1-i:i]=4*x+q;}if(b<a){sm=false;break;}}if(!sm)continue;
  Wd w;vector<int> lo(m),hi(m);bool ok=true;for(int i=0;i<m;i++){int x=pr[i];int u=w.n++,v=u;if(i)w.w.k[w.w.m-1]=1;w.w.v[w.w.m++]=u;if(!(one>>x&1)){v=w.n++;w.w.k[w.w.m-1]=w.rid++;w.w.v[w.w.m++]=v;ok=ok&&addD(w,u,v,true);}if(s>>x&1){lo[x]=v;hi[x]=u;}else{lo[x]=u;hi[x]=v;}}
  if(!ok){imp++;continue;}int o=0;for(int i=0;i+1<m;i++){int A=w.w.v[0];int x=pr[i],y=pr[i+1];int e=(s>>x&1)?lo[x]:hi[x],f=(s>>y&1)?hi[y]:lo[y];if(!lk(w,e,f,0)){ok=false;break;}}
  for(int x=0;ok&&x<m;x++)ok=ok&&addD(w,hi[x],lo[(x+1)%m]);if(!ok||!okw(w)){imp++;continue;}for(int x=0;x<m;x++){w.ol[x]=lo[x];w.oh[x]=hi[x];}
  vector<S> K;if(win(w,K,CAP)){cl0++;continue;}string nm;for(int i=0;i<m;i++)nm+=((one>>pr[i]&1)?" .":(s>>pr[i]&1)?" -":" +")+to_string(pr[i]);if(getenv("ORD")){vector<int> q(m);iota(q.begin(),q.end(),0);do{bool g=true;for(int i=0;i+1<m;i++)if((one>>q[i]&1)&&!(one>>q[i+1]&1))g=false;if(!g)continue;Wd y=w;y.no=m;for(int i=0;i<m;i++){y.ol[i]=w.ol[q[i]];y.oh[i]=w.oh[q[i]];}if(win(y,K,CAP)){cl0++;continue;}string z=nm+" o";for(int c:q)z+=to_string(c);rs.push_back({y,z});}while(next_permutation(q.begin(),q.end()));}else rs.push_back({w,nm});}
 while(next_permutation(pr.begin(),pr.end()));
 printf("m=%d: excluded %ld closed without crossing %ld to search %zu\n",m,imp,cl0,rs.size());fflush(stdout);

 const char*sel=getenv("SEL");vector<Rt> r2;for(auto&r:rs)if(!sel||r.nm.find(sel)!=string::npos)r2.push_back(r);rs=r2;

 struct T{Wd w;int r,d;};vector<T> st;size_t N=rs.size();vector<long> live(N,1),done(N),spl(N);vector<int> md(N);for(size_t i=0;i<N;i++)st.push_back({rs[i].w,(int)i,0});mutex mu;long busy=0;long fl=0;int NT=getenv("NT")?atoi(getenv("NT")):24;auto t0=time(0);double TM=atof(getenv("TM"));auto rep=t0;
 vector<thread> th;for(int k=0;k<NT;k++)th.emplace_back([&,k]{mt19937 g(k+7);while(time(0)-t0<TM){T t;{unique_lock<mutex> lo(mu);if(st.empty()){if(!busy)return;lo.unlock();this_thread::sleep_for(chrono::milliseconds(20));continue;}t=st.back();st.pop_back();busy++;}
   bool ok=false;for(int sd=0;sd<TR&&!ok&&time(0)-t0<TM;sd++){Run R;R.budget=LIM;R.rg.seed(g());greedy(t.w,0,R,sd?0.2+0.1*(g()%10):0);ok=!R.open;}
   vector<Wd> ch;bool full_=false;if(!ok){Run R;R.budget=5;R.rg.seed(g());greedy(t.w,0,R,0.05,&ch);if(ch.empty()&&R.open)full_=true;}
   lock_guard<mutex> lo(mu);busy--;live[t.r]--;md[t.r]=max(md[t.r],t.d);if(ok||(!full_&&ch.empty()))done[t.r]++;else if(full_){fl++;printf("FULL %s\n",rs[t.r].nm.c_str());live[t.r]+=1000000;}else{spl[t.r]++;for(auto&x:ch){st.push_back({x,t.r,t.d+1});live[t.r]++;}}
   if(!live[t.r]){printf("%s : closed, splits %ld ends %ld depth %d, %lds\n",rs[t.r].nm.c_str(),spl[t.r],done[t.r],md[t.r],(long)(time(0)-t0));fflush(stdout);}
   if(time(0)-rep>=60){rep=time(0);printf("  t=%ld stack %zu full %ld :",(long)(rep-t0),st.size(),fl);for(size_t i=0;i<N;i++)printf(" [%ld live %ld split %ld done d%d]",live[i],spl[i],done[i],md[i]);puts("");fflush(stdout);}}});for(auto&t:th)t.join();puts("end");}
