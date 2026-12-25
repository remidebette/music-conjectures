// An exact game on every small case of the growth of one common stretch (notes/problems/arxiv-2610.05068.md).
// P is the path 0..n-1 cut into k common stretches, D a cycle through them in any order and direction,
// A one of the stretches. We name a path linked to P that contains A and has no crossing yet; the
// opponent says where its crossing cuts A (a crossing that does not cut A makes A grow,
// `Backbite.IsLoop.grow_of_crossing`); its two edges are added. When every linked path that contains A
// has a crossing and A has not grown, the case has run out: then we may name any linked path, and the
// opponent any crossing of it.
//
// Output: "0" cases grow on the edges of P and D; "1", "2", ... need at most that many paths containing A;
// ">=11" cases ran out for some answers, and one further path was then enough (12: two, ...); "FAILED": more
// than the cap. Then the positions that ran out: the ends of A, the next vertex of D at each, the paths
// needed, the neighbours in D of the ends of P, the edges out of P.
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_game scripts/backbite_game.cpp
// Use:    out/backbite_game k "sizes of the other stretches" "sizes of A" cap threads (0: either end of A | 1: its left end)
//         out/backbite_game 6 "3" "2 3 4 5" 3 8 0     (seconds)
//         out/backbite_game 7 "3" "4 5" 3 16 1        (under a minute)
#include <bits/stdc++.h>
#include <atomic>
#include <thread>
#include <mutex>
using namespace std; typedef uint32_t U; typedef array<char,24> P;
struct H{size_t operator()(const P&p)const{uint64_t h=1469598103934665603ull;for(char c:p){h^=(unsigned char)c;h*=1099511628211ull;}return h;}};
struct Ctx{int n,l,r,vl,vr;bool fixed;};
typedef array<U,24> G;
static atomic<long> CUT{0}; // searches given up, counted as "does not grow"
static bool explore(const Ctx&c,const G&g,vector<P>*keep){ unordered_set<P,H> seen; vector<P> q; P p{};for(int i=0;i<c.n;i++)p[i]=i;seen.insert(p);q.push_back(p);int n=c.n;
  for(size_t h=0;h<q.size();h++){ if(q.size()>2000000){CUT++;return false;} p=q[h];int pos[24];for(int i=0;i<n;i++)pos[(int)p[i]]=i; bool kp=true;for(int x=c.l;x<c.r&&kp;x++)kp=abs(pos[x]-pos[x+1])==1;
    bool cl=g[(int)p[0]]>>p[n-1]&1; if(kp&&(cl||abs(pos[c.l]-pos[c.vl])==1||(!c.fixed&&abs(pos[c.r]-pos[c.vr])==1)))return true;
    if(kp&&keep){bool cr=false;for(int j=1;j+2<n;j++)cr|=(g[(int)p[0]]>>p[j+1]&1)&&(g[(int)p[n-1]]>>p[j]&1);if(!cr)keep->push_back(p);}
    for(int e=0;e<2;e++){P a=p;if(e)reverse(a.begin(),a.begin()+n);for(int j=2;j<n;j++)if(g[(int)a[0]]>>a[j]&1){P b=a;reverse(b.begin(),b.begin()+j);if(b[0]>b[n-1])reverse(b.begin(),b.begin()+n);if(seen.insert(b).second)q.push_back(b);}} }
  return false;}
static void add(G&g,int a,int b){if(a!=b){g[a]|=1u<<b;g[b]|=1u<<a;}}
static vector<G> crossings(const Ctx&c,const G&g,const P&p){vector<G> v;for(int j=0;j+1<c.n;j++){int a=p[j],b=p[j+1];if(min(a,b)>=c.l&&max(a,b)<=c.r&&abs(a-b)==1){G x=g;add(x,p[0],b);add(x,p[c.n-1],a);v.push_back(x);}}return v;}
// least number of paths needed, capped
static int depth(const Ctx&c,const G&g,int cap,P*best=nullptr){vector<P> ks;if(explore(c,g,&ks))return 0;if(cap==0)return 1;
  // distinct questions: by ends and direction of A
  map<array<int,3>,P> m;for(auto&p:ks){int pos[24];for(int i=0;i<c.n;i++)pos[(int)p[i]]=i;bool f=pos[c.l]<pos[c.r];m.emplace(array<int,3>{f?p[0]:p[c.n-1],f?p[c.n-1]:p[0],0},p);}
  int res=cap+1;for(auto&[k,p]:m){int w=0;for(auto&x:crossings(c,g,p)){w=max(w,1+depth(c,x,min(cap,res-1)-1));if(w>=res)break;}if(w<res){res=w;if(best)*best=p;}if(res==1)break;}return res;}
// all paths reached: those with no crossing in g; keepA only those containing A
static bool explore2(const Ctx&c,const G&g,vector<P>&free,size_t&tot,size_t&withA,vector<P>&allA){ unordered_set<P,H> seen;vector<P> q;P p{};for(int i=0;i<c.n;i++)p[i]=i;seen.insert(p);q.push_back(p);int n=c.n;withA=0;
  for(size_t h=0;h<q.size();h++){p=q[h];int pos[24];for(int i=0;i<n;i++)pos[(int)p[i]]=i;bool kp=true;for(int x=c.l;x<c.r&&kp;x++)kp=abs(pos[x]-pos[x+1])==1;bool cl=g[(int)p[0]]>>p[n-1]&1;if(kp&&(cl||abs(pos[c.l]-pos[c.vl])==1||(!c.fixed&&abs(pos[c.r]-pos[c.vr])==1)))return true;
   bool cr=cl;for(int j=1;j+2<n;j++)cr|=(g[(int)p[0]]>>p[j+1]&1)&&(g[(int)p[n-1]]>>p[j]&1);withA+=kp;if(kp)allA.push_back(p);if(!cr)free.push_back(p);
   for(int e=0;e<2;e++){P a=p;if(e)reverse(a.begin(),a.begin()+n);for(int j=2;j<n;j++)if(g[(int)a[0]]>>a[j]&1){P b=a;reverse(b.begin(),b.begin()+j);if(b[0]>b[n-1])reverse(b.begin(),b.begin()+n);if(seen.insert(b).second)q.push_back(b);}}}tot=q.size();return false;}
static vector<G> anycross(const Ctx&c,const G&g,const P&p){vector<G> v;for(int j=0;j+1<c.n;j++){G x=g;add(x,p[0],p[j+1]);add(x,p[c.n-1],p[j]);v.push_back(x);}return v;}
static thread_local G BASE;static mutex pm;static atomic<long> FIX{0};static map<string,long> FX;
// after the paths containing A are used up: least number of further paths of any kind; -1 if more than cap
static int rest(const Ctx&c,const G&g,int cap){vector<P> f,al;size_t t,w;if(explore2(c,g,f,t,w,al))return 0;if(cap==0||f.empty())return -1;vector<pair<size_t,P>> sc;size_t bs=1e9;for(auto&p:f){size_t s=0;for(auto&y:anycross(c,g,p)){s+=!explore(c,y,nullptr);if(s>bs+2)break;}bs=min(bs,s);sc.push_back({s,p});if(!s)return 1;}
  sort(sc.begin(),sc.end());int res=99;for(size_t i=0;i<sc.size()&&i<4;i++){int m=0;for(auto&y:anycross(c,g,sc[i].second)){int r=rest(c,y,min(cap,res-1)-1);if(r<0){m=99;break;}m=max(m,r);}res=min(res,m+1);if(res<=2)break;}return res>=99?-1:res;}
// value: 0 grows at once; 1..9 number of paths containing A used; 10+x: a fixpoint was met, x further paths needed there
static int play(const Ctx&c,const G&g,int cap,int&fp){vector<P> ks;if(explore(c,g,&ks))return 0;if(ks.empty()){FIX++;int r=rest(c,g,cap);string s="n="+to_string(c.n)+" A="+to_string(c.l)+".."+to_string(c.r)+" next "+to_string(c.vl)+" "+to_string(c.vr)+" more="+to_string(r)+" ends";for(int e:{0,c.n-1}){int z=-1;for(int b=0;b<c.n;b++)if((BASE[e]>>b&1)&&abs(b-e)!=1)z=b;s+=" "+to_string(z);}s+=" edges";for(int a=0;a<c.n;a++)for(int b=a+2;b<c.n;b++)if(g[a]>>b&1)s+=" "+to_string(a)+"-"+to_string(b);{lock_guard<mutex> l(pm);FX[s]++;}return r<0?-1:10+r;}
  vector<G> best;size_t bs=1e9;for(auto&p:ks){vector<G> sv;for(auto&y:crossings(c,g,p)){if(!explore(c,y,nullptr))sv.push_back(y);if(sv.size()>=bs)break;}if(sv.size()<bs){bs=sv.size();best=sv;}if(!bs)break;}
  int r=1;for(auto&y:best){int d=play(c,y,cap,fp);if(d<0)return -1;r=max(r,d>=10?d:d+1);}return r;}
int main(int ac,char**av){int k=atoi(av[1]);auto rd=[](string s){vector<int>v;stringstream t(s);int x;while(t>>x)v.push_back(x);return v;};vector<int> so=rd(av[2]),sa=rd(av[3]);int cap=atoi(av[4]),T=atoi(av[5]);bool fx=ac>6&&atoi(av[6]);
 struct J{vector<int> pi;int sg;};vector<J> js;vector<int> pi(k);iota(pi.begin(),pi.end(),0);do{if(pi[0])break;for(int sg=0;sg<(1<<k);sg+=2)js.push_back({pi,sg});}while(next_permutation(pi.begin(),pi.end()));
 atomic<size_t> nx{0};mutex mu;map<int,long> hist;map<int,vector<string>> ex;vector<thread> th;
 for(int t=0;t<T;t++)th.emplace_back([&]{map<int,long> hi;for(size_t ji;(ji=nx++)<js.size();){auto&[pi,sg]=js[ji];vector<int> mate(2*k);for(int i=0;i<k;i++){int b=pi[i],c=pi[(i+1)%k];int x=2*b+!(sg>>b&1),y=2*c+(sg>>c&1);mate[x]=y;mate[y]=x;}bool ok=true;for(int i=0;i<2*k;i++)ok&=mate[i]!=((i&1)?(i+1)%(2*k):(i+2*k-1)%(2*k));if(!ok)continue;
   for(int A=0;A<k;A++)for(int la:sa){long cnt=1;for(int i=1;i<k;i++)cnt*=so.size();for(long cc=0;cc<cnt;cc++){vector<int> L(k),st(k+1,0);long z=cc;for(int i=0;i<k;i++){if(i==A)L[i]=la;else{L[i]=so[z%so.size()];z/=so.size();}st[i+1]=st[i]+L[i];}int n=st[k];if(n>24)continue;
     auto v=[&](int e){return e&1?st[e/2+1]-1:st[e/2];};bool dup=false;for(int e=0;e<2*k;e++)dup|=abs(v(e)-v(mate[e]))==1||(min(v(e),v(mate[e]))==0&&max(v(e),v(mate[e]))==n-1);if(dup)continue;
     Ctx c{n,st[A],st[A+1]-1,v(mate[2*A]),v(mate[2*A+1]),fx};G g{};for(int x=0;x+1<n;x++)add(g,x,x+1);for(int e=0;e<2*k;e++)add(g,v(e),v(mate[e]));
     BASE=g;int fp=0;int d=play(c,g,cap,fp);if(d<0)d=99;hi[d]++;if(d>=100){lock_guard<mutex> l(mu);if(ex[d].size()<6){string s="A="+to_string(A)+" D:";for(int i=0;i<k;i++)s+=string(sg>>pi[i]&1?" -":" ")+to_string(pi[i])+"("+to_string(L[pi[i]])+")";ex[d].push_back(s);}}}}}
   lock_guard<mutex> l(mu);for(auto&[a,b]:hi)hist[a]+=b;});
 for(auto&x:th)x.join();printf("k=%d sizes %s A %s %s:",k,av[2],av[3],fx?"left end":"either end");for(auto&[a,b]:hist)printf("  %s%d: %ld",a>cap?">=":"",a,b);puts("");for(auto&[d,v]:ex)for(auto&s:v)printf("   %d: %s\n",d,s.c_str());printf("positions that ran out %ld, searches given up %ld\n",FIX.load(),CUT.load());int q=0;for(auto&[a,b]:FX)if(q++<100000)printf("  %s\n",a.c_str());}
