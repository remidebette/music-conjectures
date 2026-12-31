// Complete search for the Sidon sets, in the sense of Babai and Sos, of (Z/8)^n that are kept by a
// linear map A, that is the unions of orbits of A (`notes/problems/green31-above-cube-root.md`,
// "The other direction").
//
//   g++ -O3 -march=native -pthread -o sidon_invariant_orbit_search scripts/sidon_invariant_orbit_search.cpp
//   sidon_invariant_orbit_search CASE key=value ...
//   CASE: v2 (order 3 in (Z/8)^2), v3 (order 7 in (Z/8)^3), and in (Z/8)^4: o15, o5, o3f (order 3,
//         no fixed point), o7, o3p (order 3, fixed plane)
//   sym=0/1 (reduction by the maps that commute with A)   T=n (sets of at least n elements; with
//   strict=1, of more than the best so far, which starts at T)   mode=run|est|hist|rnd (est: size of
//   the search by random descents)   thr=threads   secs=time limit   items=N log=file (a run that can
//   be resumed)   sub=1 (only the orbits inside 2G)   desc=N seed=S (for est and rnd)
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
#include <atomic>
#include <immintrin.h>
using namespace std; typedef unsigned short u16; typedef unsigned long long u64;
static inline int add(int a,int b){return ((a&03333)+(b&03333))^((a^b)&04444);}
static int NEG[4096]; static inline int sub(int a,int b){return add(a,NEG[b]);}
static int smul(int k,int a){int r=0;for(int i=0;i<(k&7);i++)r=add(r,a);return r;}
static int c4(int a,int b,int c,int d){return (a&7)|(b&7)<<3|(c&7)<<6|(d&7)<<9;}
static int co(int v,int i){return v>>(3*i)&7;}
const int W=24; struct alignas(64) M{u64 w[W];
 void z(){memset(w,0,sizeof w);} bool g(int i)const{return w[i>>6]>>(i&63)&1;} void s(int i){w[i>>6]|=1ull<<(i&63);} void c(int i){w[i>>6]&=~(1ull<<(i&63));}
 void andn(const M&o){for(int i=0;i<W;i++)w[i]&=~o.w[i];} void an(const M&o){for(int i=0;i<W;i++)w[i]&=o.w[i];}
 int pc()const{int r=0;for(int i=0;i<W;i++)r+=__builtin_popcountll(w[i]);return r;}};
int n,Gs; array<int,4> Aim; // images of unit vectors
struct Af{array<int,4> im;int t;}; int ap(const Af&f,int v){int r=f.t;for(int i=0;i<4;i++)r=add(r,smul(co(v,i),f.im[i]));return r;}
vector<vector<int>> O; int orb[4096]; int no,bigsz,nbig; vector<M> adj; vector<M> KS,KD; M self,BIG,FIX; int fcap;
bool defsidon(const vector<int>&s){ // straight from the definition
 static thread_local int cnt[4096]; static thread_local int st=0; st++; 
 for(size_t i=0;i<s.size();i++)for(size_t j=i+1;j<s.size();j++){int x=add(s[i],s[j]);if(cnt[x]==st)return false;cnt[x]=st;}
 for(int a:s)if(cnt[add(a,a)]==st)return false; return true;}
typedef vector<u16> P; vector<P> perms; vector<P> gens; int mainrep=-1; bool sym=true,subg=false;
P perm(const Af&f){P p(no);vector<char>seen(no,0);for(int i=0;i<no;i++){int k=orb[ap(f,O[i][0])];for(int e:O[i])if(orb[ap(f,e)]!=k){puts("BAD MAP");exit(1);}if(seen[k]||O[k].size()!=O[i].size()){puts("NOT BIJ");exit(1);}seen[k]=1;p[i]=k;}return p;}
// ring multiplication modulo x^d = sum red[i]x^i
int rd; int red[4]; int rmul(int a,int b){int r=0,cur=a;for(int i=0;i<rd;i++){r=add(r,smul(co(b,i),cur));int top=co(cur,rd-1);int s=(cur<<3)&((1<<(3*rd))-1);for(int j=0;j<rd;j++)s=add(s,smul(top*red[j],1<<(3*j)));cur=s;}return r;}
int rpow(int a,int k){int r=1;while(k--)r=rmul(r,a);return r;}
int rord(int a){int r=a,k=1;while(r!=1){r=rmul(r,a);k++;}return k;}
bool unit(int u){int r=u;for(int i=0;i<70000;i++){if(r==1)return true;r=rmul(r,u);if(r==0)return false;}return false;}
vector<int> units(){vector<int>v;int m=1<<(3*rd);vector<char> ok(m,0);for(int u=1;u<m;u++)if(u&01111)v.push_back(u);return v;}
struct St{int sz;int ns;u16 S[72];int nd;u16 D[5200];M cand;};
int rem(const M&c){int a=0,f=0;for(int i=0;i<W;i++){a+=__builtin_popcountll(c.w[i]&BIG.w[i]);f+=__builtin_popcountll(c.w[i]&FIX.w[i]);}return a*bigsz+min(f,fcap);}
atomic<int> best{0};int strict=1; bool cut(int ub){return strict?ub<=best:ub<best;}

bool addorb(const St&a,int i,St&b,const M&cand,bool prune=false){ // b = a + orbit i ; cand = orbits still wanted
 // returns false as soon as the bound cuts the child (only when prune; a child large enough to be recorded is never cut)
 const auto&o=O[i];int r=o[0],k=o.size();b.sz=a.sz+k;bool pr2=prune&&(strict?b.sz<=best:b.sz<best);
 b.cand=cand;b.cand.an(adj[i]);b.cand.c(i);if(pr2&&cut(b.sz+rem(b.cand)))return false;
 for(int x=0;x<a.nd;x++)b.cand.c(orb[add(r,a.D[x])]);
 if(pr2&&cut(b.sz+rem(b.cand)))return false;
 for(int x=0;x<a.ns;x++){int p=a.S[x];b.cand.andn(KS[add(p,r)]);b.cand.andn(KD[sub(p,r)]);}
 int nr=NEG[r];
 for(int x=0;x<a.ns;x++){int pr=add(a.S[x],nr);for(int y=0;y<=x;y++)b.cand.c(orb[add(pr,a.S[y])]);
  int np=add(r,NEG[a.S[x]]);for(int e:o){b.cand.c(orb[add(np,e)]);b.cand.c(orb[add(pr,e)]);}}
 if(pr2&&cut(b.sz+rem(b.cand)))return false;
 b.ns=a.ns;memcpy(b.S,a.S,a.ns*2);b.nd=a.nd;memcpy(b.D,a.D,a.nd*2);
 for(int e:o){int ne=NEG[e];for(int x=0;x<b.ns;x++){int d=add(b.S[x],ne);b.D[b.nd++]=d;b.D[b.nd++]=NEG[d];}b.S[b.ns++]=e;}
 return true;}
mutex mu; vector<vector<int>> found; int foundsz=0;
void rec(const St&s){ if(s.sz>=best&&(!strict||s.sz>best)){lock_guard<mutex>l(mu);if(s.sz>best||s.sz>foundsz){found.clear();foundsz=s.sz;best=s.sz;}
  if(s.sz==foundsz){vector<int>v(s.S,s.S+s.ns);sort(v.begin(),v.end());if(!defsidon(v)){puts("INTERNAL ERROR not sidon");exit(1);}if(found.size()<2000000)found.push_back(v);if(found.size()==1){printf("size %d:",s.sz);for(int e:v)printf(" %d%d%d%d",co(e,0),co(e,1),co(e,2),co(e,3));puts("");fflush(stdout);}}}}
typedef vector<const P*> Grp;
struct Br{int o;M cand;Grp g;};
vector<Br> branches(const St&s,const Grp&g){ // orbital branching: classes of candidates under g
 vector<int>uf(no);iota(uf.begin(),uf.end(),0);function<int(int)>f=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;};
 for(auto p:g)for(int i=0;i<no;i++)if(s.cand.g(i)){int j=(*p)[i];if(!s.cand.g(j)){puts("cand not invariant");exit(1);}int a=f(i),b=f(j);if(a!=b)uf[max(a,b)]=min(a,b);}
 map<int,vector<int>>cl;for(int i=0;i<no;i++)if(s.cand.g(i))cl[f(i)].push_back(i);
 vector<vector<int>>c;for(auto&x:cl)c.push_back(x.second);stable_sort(c.begin(),c.end(),[](auto&a,auto&b){return a.size()>b.size();});
 vector<Br>r;M cur=s.cand;for(auto&x:c){Br b;b.o=x[0];b.cand=cur;for(auto p:g)if((*p)[x[0]]==x[0])b.g.push_back(p);r.push_back(move(b));for(int i:x)cur.c(i);}
 return r;}
struct Th{vector<St> st;u64 nodes=0;u64 hist[70]={0};bool nob=false;double tend;bool stop=false;};
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
void dfs(Th&t,int d){St&s=t.st[d];t.nodes++;if(!(t.nodes&4095)&&now()>t.tend)t.stop=true;if(t.stop)return;t.hist[min(s.sz,69)]++;rec(s);
 if(!t.nob&&cut(s.sz+rem(s.cand)))return; St&b=t.st[d+1];
 int nb=0,nf=0;for(int i=0;i<W;i++){nb+=__builtin_popcountll(s.cand.w[i]&BIG.w[i]);nf+=__builtin_popcountll(s.cand.w[i]&FIX.w[i]);}
 M c=s.cand;for(int w=0;w<W;w++)while(c.w[w]){int i=w*64+__builtin_ctzll(c.w[w]);
  if(!t.nob&&cut(s.sz+nb*bigsz+min(nf,fcap)))return;
  c.w[w]&=c.w[w]-1; if(BIG.g(i))nb--;else nf--; if(addorb(s,i,b,c,!t.nob))dfs(t,d+1);else t.nodes++;if(t.stop)return;}}
// Faster search below the work items: candidates are kept as a list and each is tested against
// bitsets of S+S, S-S and S held once per expanded node. Same conditions as addorb.
struct B4{u64 w[64];void z(){memset(w,0,sizeof w);}bool g(int i)const{return w[i>>6]>>(i&63)&1;}void s(int i){w[i>>6]|=1ull<<(i&63);}};
struct Nd{int sz,ns;u16 S[72];B4 SS,DS,MS;int nc;u16 c[1600];};
vector<vector<u16>> SL,DL; vector<vector<char>> AJ;
void mklists(){SL.resize(no);DL.resize(no);AJ.assign(no,vector<char>(no,0));for(int i=0;i<no;i++){set<int>a,b;for(int x:O[i])for(int y:O[i]){a.insert(add(x,y));if(x!=y)b.insert(sub(x,y));}SL[i].assign(a.begin(),a.end());DL[i].assign(b.begin(),b.end());for(int j=0;j<no;j++)AJ[i][j]=adj[i].g(j);}}
struct Th2{vector<Nd> st;u64 nodes=0;double tend;bool stop=false;};
static inline bool okpair(const Nd&s,int i,int r,int nr,int k){
 if(!AJ[i][k])return false;for(int z:O[k])if(s.SS.g(add(z,r))|s.DS.g(add(z,nr)))return false;
 for(int x:SL[k])if(s.MS.g(add(x,nr)))return false; for(int x:DL[k])if(s.MS.g(add(x,r)))return false;
 int z=O[k][0],nz=NEG[z];for(int x:SL[i])if(s.MS.g(add(x,nz)))return false; for(int x:DL[i])if(s.MS.g(add(x,z)))return false; return true;}
void dfs2(Th2&t,int d){Nd&s=t.st[d];Nd&b=t.st[d+1]; int nb=0,nf=0;for(int a=0;a<s.nc;a++)(s.c[a]<nbig?nb:nf)++;
 for(int a=0;a<s.nc;a++){int B=best;int need=strict?B+1:B; if(s.sz+nb*bigsz+min(nf,fcap)<need)return;
  int i=s.c[a];if(i<nbig)nb--;else nf--; t.nodes++;if(!(t.nodes&16383)&&now()>t.tend)t.stop=true;if(t.stop)return;
  int r=O[i][0],nr=NEG[r],bs=s.sz+(int)O[i].size();b.nc=0;int cb=nb,cf=nf;bool ck=bs<need,dead=ck&&bs+cb*bigsz+min(cf,fcap)<need;
  for(int j=a+1;j<s.nc&&!dead;j++){int k=s.c[j];if(okpair(s,i,r,nr,k))b.c[b.nc++]=k;else{(k<nbig?cb:cf)--;if(ck&&bs+cb*bigsz+min(cf,fcap)<need)dead=true;}}
  if(dead)continue; b.sz=bs;b.ns=s.ns;memcpy(b.S,s.S,2*s.ns);for(int e:O[i])b.S[b.ns++]=e;
  if(bs>=need){St q;q.sz=bs;q.ns=b.ns;memcpy(q.S,b.S,2*b.ns);rec(q);}
  if(!b.nc)continue; b.SS=s.SS;b.DS=s.DS;b.MS=s.MS;for(int x=s.ns;x<b.ns;x++){int e=b.S[x],ne=NEG[e];b.MS.s(e);for(int y=0;y<=x;y++){b.SS.s(add(e,b.S[y]));if(y<x){int q=add(b.S[y],ne);b.DS.s(q);b.DS.s(NEG[q]);}}}
  dfs2(t,d+1);if(t.stop)return;}}
void start2(Th2&t,const St&a){Nd&s=t.st[0];s.sz=a.sz;s.ns=a.ns;memcpy(s.S,a.S,2*a.ns);s.SS.z();s.DS.z();s.MS.z();for(int x=0;x<a.ns;x++){s.MS.s(a.S[x]);for(int y=0;y<=x;y++)s.SS.s(add(a.S[x],a.S[y]));}for(int x=0;x<a.nd;x++)s.DS.s(a.D[x]);s.nc=0;for(int i=0;i<no;i++)if(a.cand.g(i))s.c[s.nc++]=i;}
struct Item{St s;Grp g;};
double estwalk(St s,Grp g,mt19937_64&R,vector<double>&lev,int d0){double w=1,tot=0;int d=d0;static thread_local St b;
 while(1){tot+=w;if((int)lev.size()<=d)lev.resize(d+1);lev[d]+=w;rec(s);if(cut(s.sz+rem(s.cand)))return tot;
  if(!g.empty()){auto br=branches(s,g);vector<Br*>ok;for(auto&x:br)if(!cut(s.sz+rem(x.cand)))ok.push_back(&x);if(ok.empty())return tot;w*=ok.size();Br&x=*ok[R()%ok.size()];M cc=x.cand;addorb(s,x.o,b,cc);s=b;g=x.g;}
  else{vector<int>c;M m=s.cand;int k=0;for(int w2=0;w2<W;w2++)while(m.w[w2]){if(cut(s.sz+rem(m)))goto done;c.push_back(w2*64+__builtin_ctzll(m.w[w2]));m.w[w2]&=m.w[w2]-1;}
   done:if(c.empty())return tot;k=R()%c.size();w*=c.size();m=s.cand;for(int j=0;j<=k;j++)m.c(c[j]);addorb(s,c[k],b,m);s=b;}
  d++;}}
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);string cs=v[1];map<string,string>o;for(int i=2;i<c;i++){string a=v[i];auto k=a.find('=');o[a.substr(0,k)]=a.substr(k+1);}
 auto I=[&](string k,int d){return o.count(k)?stoi(o[k]):d;};sym=I("sym",1);subg=I("sub",0);strict=I("strict",1);best=I("T",0);string mode=o.count("mode")?o["mode"]:"run";
 for(int a=0;a<4096;a++)NEG[a]=c4(-co(a,0),-co(a,1),-co(a,2),-co(a,3));
 n=cs=="v2"?2:cs=="v3"?3:4;Gs=1<<(3*n);
 vector<Af> maps,gmaps;int mrep=-1; Af id{{1,8,64,512},0};
 auto roots=[&](){vector<int>r;int x=8;for(int a=0;a<(1<<(3*rd));a++){int s=0; // roots of defining polynomial
   s=rpow(a,rd);for(int j=0;j<rd;j++)s=sub(s,smul(red[j],rpow(a,j)));if(s==0)r.push_back(a);}(void)x;return r;};
 auto elem=[&](int ord){int x=8,k=rord(x);printf("order of x = %d\n",k);int a=rpow(x,k/ord);if(rord(a)!=ord){puts("bad order");exit(1);}return a;};
 if(cs=="o15"||cs=="o5"||cs=="o3f"){rd=4;red[0]=red[1]=7;red[2]=red[3]=0;int z=elem(15);printf("x^4 has order %d\n",rord(rpow(8,4)));if(rord(rpow(8,4))==15)z=rpow(8,4);
  int a=cs=="o15"?z:cs=="o5"?rpow(z,3):rpow(z,5);for(int i=0;i<4;i++)Aim[i]=rmul(a,1<<(3*i));
  if(cs!="o3f"){auto rt=roots();printf("ring automorphisms %zu\n",rt.size());for(int r:rt)for(int u:units()){Af f=id;for(int i=0;i<4;i++)f.im[i]=rmul(u,rpow(r,i));maps.push_back(f);}}
  else{ // V free of rank 2 over Z/8[a], basis e=1,f=x ; unit vectors expressed by brute force
   int e=1,f=8,ae=a,af=rmul(a,f);vector<array<int,4>>cf(4096);vector<char>h(4096,0);for(int t=0;t<4096;t++){int s=add(add(smul(co(t,0),e),smul(co(t,1),ae)),add(smul(co(t,2),f),smul(co(t,3),af)));if(h[s]){puts("not basis");exit(1);}h[s]=1;cf[s]={co(t,0),co(t,1),co(t,2),co(t,3)};}
   auto mk=[&](int ie,int iff,int j,Af&g)->bool{int aj=rpow(a,j);int im[4]={ie,rmul(aj,ie),iff,rmul(aj,iff)};g.t=0;for(int i=0;i<4;i++){auto q=cf[1<<(3*i)];g.im[i]=0;for(int k=0;k<4;k++)g.im[i]=add(g.im[i],smul(q[k],im[k]));}
     vector<char>s(4096,0);for(int t=0;t<4096;t++){int y=ap(g,t);if(s[y])return false;s[y]=1;}return true;};
   Af g;for(int j=1;j<=2;j++)for(int b=0;b<4096;b++)if(mk(e,b,j,g))maps.push_back(g);
   mt19937 R(1);for(int k=0;k<60;k++)if(mk(R()%4096,R()%4096,1,g))gmaps.push_back(g);mrep=e;}
 }else if(cs=="o7"||cs=="v3"){rd=3;red[0]=red[1]=7;red[2]=0;int a=elem(7);for(int i=0;i<3;i++)Aim[i]=rmul(a,1<<(3*i));Aim[3]=512;
  for(int r:roots())for(int u:units())for(int m=1;m<8;m+=2)for(int t=0;t<8;t++){if(cs=="v3"&&(m>1||t))continue;Af f=id;for(int i=0;i<3;i++)f.im[i]=rmul(u,rpow(r,i));f.im[3]=smul(m,512);f.t=smul(t,512);maps.push_back(f);}
 }else{rd=2;red[0]=red[1]=7;int a=elem(3);Aim={a,rmul(a,8),64,512};
  for(int r:roots())for(int u:units()){Af f=id;f.im[0]=u;f.im[1]=rmul(u,r);if(cs=="v2"){maps.push_back(f);continue;}gmaps.push_back(f);}
  if(cs=="o3p"){mrep=1;for(int r:roots())for(int p=0;p<64;p++)for(int q=0;q<64;q++){int det=(p&7)*(q>>3)-(p>>3)*(q&7);if(!(det&1))continue;Af f=id;f.im[1]=r;f.im[2]=p<<6;f.im[3]=q<<6;maps.push_back(f);gmaps.push_back(f);}
   for(int t=64;t<4096;t*=8){Af f=id;f.t=t;gmaps.push_back(f);}}
 }
 // orbits: long ones first, fixed points last
 Af A{Aim,0};fill(orb,orb+4096,-1);vector<vector<int>>L,F;{vector<char>s(4096,0);for(int x=0;x<Gs;x++)if(!s[x]){vector<int>q;int y=x;do{q.push_back(y);s[y]=1;y=ap(A,y);}while(y!=x);(q.size()>1?L:F).push_back(q);}}
 for(auto&q:L)if(q.size()!=L[0].size()){puts("mixed sizes: unsupported");return 1;}
 O=L;O.insert(O.end(),F.begin(),F.end());no=O.size();nbig=L.size();bigsz=L[0].size();for(int i=0;i<no;i++)for(int e:O[i])orb[e]=i;
 {int f=F.size();int inv=0;for(auto&q:F)if(q[0]&&add(q[0],q[0])==0)inv++;fcap=1;while((fcap+1)*fcap<=f-1+inv)fcap++;}
 printf("case %s: %d orbits of size %d, %zu fixed, fixed cap %d\n",v[1],nbig,bigsz,F.size(),fcap);
 BIG.z();FIX.z();self.z();for(int i=0;i<no;i++){(i<nbig?BIG:FIX).s(i);if(defsidon(O[i])){bool in=true;if(subg)for(int k=0;k<4;k++)if(co(O[i][0],k)&1)in=false;if(in)self.s(i);}}
 printf("orbits that are Sidon: %d (big) %d (fixed)\n",(int)[&]{M m=self;m.an(BIG);return m.pc();}(),(int)[&]{M m=self;m.an(FIX);return m.pc();}());
 adj.resize(no);KS.resize(4096);KD.resize(4096);for(auto&m:adj)m.z();for(auto&m:KS)m.z();for(auto&m:KD)m.z();u64 na=0;
 for(int i=0;i<no;i++)if(self.g(i))for(int j=i+1;j<no;j++)if(self.g(j)){vector<int>u=O[i];u.insert(u.end(),O[j].begin(),O[j].end());if(defsidon(u)){adj[i].s(j);adj[j].s(i);na++;}}
 printf("compatible pairs %llu density %.3f\n",na,na/(self.pc()*(self.pc()-1)/2.0));
 for(int i=0;i<no;i++)for(int a:O[i])for(int b:O[i]){KS[add(a,b)].s(i);if(a!=b)KD[sub(a,b)].s(i);}
 if(sym){set<P>u;for(auto&f:maps)u.insert(perm(f));P e(no);iota(e.begin(),e.end(),0);u.erase(e);perms.assign(u.begin(),u.end());for(auto&f:gmaps)gens.push_back(perm(f));printf("distinct non-identity permutations of orbits: %zu, extra generators %zu\n",perms.size(),gens.size());}
 St z;z.sz=z.ns=z.nd=0;z.cand=self;
 int thr=I("thr",2);double secs=I("secs",500),t0=now();u64 pre=0;
 deque<Item> q;Grp g;for(auto&p:perms)g.push_back(&p);
 if(mrep>=0&&sym){ // force the main representative; every other set lies in the proper subgroup left when its class is removed
  int m=orb[subg?smul(2,mrep):mrep];vector<int>uf(no);iota(uf.begin(),uf.end(),0);function<int(int)>f=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;};for(auto&p:gens)for(int i=0;i<no;i++)uf[f(i)]=f(p[i]);
  for(auto p:g)if((*p)[m]!=m){puts("main rep not fixed");return 1;}
  int cs1=0;vector<int>rest;for(int i=0;i<no;i++)if(self.g(i)){if(f(i)==f(m))cs1++;else for(int e:O[i])rest.push_back(e);}
  set<int>H(rest.begin(),rest.end());H.insert(0);bool cl=true;for(int a:H)for(int b:H)if(!H.count(add(a,b)))cl=false;int inv=0;for(int a:H)if(a&&add(a,a)==0)inv++;int hb=1;while((hb+1)*hb<=(int)H.size()-1+inv)hb++;
  printf("main class: %d orbits; the rest %s a subgroup of order %zu, counting bound there %d (sets avoiding the main class are NOT searched)\n",cs1,cl?"is":"IS NOT",H.size(),hb);
  Item it;it.g=g;addorb(z,m,it.s,z.cand);q.push_back(it);pre++;
 }else q.push_back({z,g});
 if(mode=="est"){int N=I("desc",20000);mt19937_64 R(I("seed",1));vector<double>lev;double s=0,s2=0;int k=0;for(;k<N&&now()-t0<secs;k++){double e=estwalk(q[0].s,q[0].g,R,lev,0);s+=e;s2+=e*e;}
  printf("estimate %.4g +- %.2g nodes (%d descents, T=%d strict=%d, largest seen %d), %.1fs\n",s/k,sqrt((s2/k-s/k*s/k)/k),k,I("T",0),strict,foundsz,now()-t0);for(size_t i=0;i<lev.size();i++)printf("  depth %zu: %.3g\n",i,lev[i]/k);return 0;}
 if(mode=="rnd"){ // heuristic (not complete): greedy descent keeping many candidates, full search once few are left
  mklists();mt19937_64 R(I("seed",1));Th2 T;T.st.resize(72);T.tend=t0+secs;St a,b,bb;u64 runs=0;int smp=I("smp",12),lim=I("lim",60);while(now()-t0<secs){runs++;a=q[0].s;
   while(1){rec(a);vector<int>c;for(int i=0;i<no;i++)if(a.cand.g(i))c.push_back(i);if(c.empty())break;if((int)c.size()<=lim){start2(T,a);dfs2(T,0);break;}
    int bs=-1;for(int t=0;t<smp;t++){int i=c[R()%c.size()];addorb(a,i,b,a.cand);int v=rem(b.cand)+b.sz;if(v>bs){bs=v;bb=b;}}a=bb;}}
  printf("RANDOM: best %d in %llu descents, %.1fs\n",(int)best,runs,now()-t0);return 0;}
 int want=I("items",sym?2000:1);bool nob=mode=="hist";u64 hist[70]={0};
 vector<Item> fin;while(!q.empty()){Item it=move(q.front());q.pop_front();if(it.g.empty()&&(int)(q.size()+fin.size())>=want){fin.push_back(move(it));continue;}
  if(want==1&&it.g.empty()){fin.push_back(move(it));continue;}
  pre++;hist[it.s.sz]++;rec(it.s);if(!nob&&cut(it.s.sz+rem(it.s.cand)))continue;for(auto&b:branches(it.s,it.g)){Item k;addorb(it.s,b.o,k.s,b.cand);k.g=b.g;q.push_back(move(k));}}
 printf("%zu work items, %llu nodes above them\n",fin.size(),pre);
 mklists();set<int>done;u64 dn=0;if(o.count("log")){ifstream f(o["log"]);int a;u64 b;int sz;string tag;while(f>>tag>>a>>b>>sz){if(done.insert(a).second)dn+=b;if(sz>best)best=sz;}}
 printf("resuming with %zu done, %llu nodes\n",done.size(),dn);
 ofstream lg;if(o.count("log"))lg.open(o["log"],ios::app);atomic<int>nx{0};vector<thread>ts;atomic<int>nd{(int)done.size()};u64 tot=0;
 for(int t=0;t<thr;t++)ts.emplace_back([&]{if(!nob){Th2 T;T.st.resize(72);T.tend=t0+secs;while(1){int i=nx++;if(i>=(int)fin.size())break;if(done.count(i))continue;u64 b=T.nodes;T.nodes++;rec(fin[i].s);start2(T,fin[i].s);dfs2(T,0);if(T.stop)break;nd++;lock_guard<mutex>l(mu);if(lg.is_open())lg<<"D "<<i<<" "<<T.nodes-b<<" "<<best<<endl;}lock_guard<mutex>l(mu);tot+=T.nodes;return;}Th T;T.st.resize(72);T.tend=t0+secs;T.nob=nob;while(1){int i=nx++;if(i>=(int)fin.size())break;if(done.count(i))continue;u64 b=T.nodes;T.st[0]=fin[i].s;dfs(T,0);if(T.stop)break;nd++;lock_guard<mutex>l(mu);if(lg.is_open())lg<<"D "<<i<<" "<<T.nodes-b<<" "<<best<<endl;}lock_guard<mutex>l(mu);tot+=T.nodes;for(int i=0;i<70;i++)hist[i]+=T.hist[i];});
 for(auto&t:ts)t.join();bool full=nd==(int)fin.size();
 printf("%s: max %d, items %d/%zu, nodes %llu, %.1fs, sets of that size met %zu\n",full?"COMPLETE":"PARTIAL",(int)best,(int)nd,fin.size(),pre+dn+tot,now()-t0,found.size());
 if(nob){printf("hist");for(int i=0;i<70;i++)if(hist[i])printf(" %d:%llu",i,hist[i]);puts("");}
 if(I("close",0)&&perms.size()){ // closure of the found sets under the listed maps, as sets of orbits
  set<vector<int>>cl;vector<vector<int>>base;for(auto&s:found){set<int>u;for(int e:s)u.insert(orb[e]);base.emplace_back(u.begin(),u.end());}int cls=0;for(auto&b:base){if(cl.count(b))continue;cls++;cl.insert(b);for(auto&p:perms){vector<int>w;for(int i:b)w.push_back(p[i]);sort(w.begin(),w.end());cl.insert(w);}}
  printf("invariant sets of size %d in all: %zu, in %d classes\n",foundsz,cl.size(),cls);}
}
