// Largest Sidon sets, in the sense of Babai and Sos (a + b = c + d only when {a, b} = {c, d}, or a = b
// and c = d), in the abelian 2-groups of order at most 256. The results for the orders 64, 128 and 256
// are in `scripts/sidon_two_group_max_results.txt` (`notes/problems/green31-above-cube-root.md`,
// "The other direction").
//
//   g++ -O2 -o sidon_two_group_max scripts/sidon_two_group_max.cpp
//   sidon_two_group_max heur  "8.4.2" seconds seed          best set found (a lower bound)
//   sidon_two_group_max prove "8.4.2" N "4.2.1" [L] [tmax]  complete search for a set of N elements, by
//       the lists of numbers of elements of S in the classes of the quotient Q = prod Z/q_i (q_i | n_i)
//       that pass the count of pairs, up to the affine maps of G; L = levels that use orbits
//   sidon_two_group_max brute "4.4"                         plain enumeration from the definition
//       (order at most 32)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char u8;
struct B{u64 w[4];B(){w[0]=w[1]=w[2]=w[3]=0;}void set(int i){w[i>>6]|=1ull<<(i&63);}void clr(int i){w[i>>6]&=~(1ull<<(i&63));}
 bool get(int i)const{return w[i>>6]>>(i&63)&1;}int cnt()const{return __builtin_popcountll(w[0])+__builtin_popcountll(w[1])+__builtin_popcountll(w[2])+__builtin_popcountll(w[3]);}
 B operator&(const B&o)const{B r;for(int i=0;i<4;i++)r.w[i]=w[i]&o.w[i];return r;}
 void andn(const B&o){for(int i=0;i<4;i++)w[i]&=~o.w[i];}
 void orr(const B&o){for(int i=0;i<4;i++)w[i]|=o.w[i];}};
int cntand(const B&a,const B&b){int r=0;for(int i=0;i<4;i++)r+=__builtin_popcountll(a.w[i]&b.w[i]);return r;}
int n,rk;vector<int> ty;u8 A[256][256],S_[256][256];B halfs[256];
vector<int> parse(string s){vector<int>v;stringstream ss(s);string t;while(getline(ss,t,'.'))v.push_back(stoi(t));return v;}
vector<int> dec(int x){vector<int>c(rk);for(int i=0;i<rk;i++){c[i]=x%ty[i];x/=ty[i];}return c;}
int enc(const vector<int>&c){int x=0;for(int i=rk-1;i>=0;i--)x=x*ty[i]+((c[i]%ty[i]+ty[i])%ty[i]);return x;}
void init(string s){ty=parse(s);rk=ty.size();n=1;for(int a:ty)n*=a;
 for(int a=0;a<n;a++)for(int b=0;b<n;b++){auto x=dec(a),y=dec(b),z=x;for(int i=0;i<rk;i++){z[i]=x[i]+y[i];x[i]-=y[i];}A[a][b]=enc(z);S_[a][b]=enc(x);}
 for(int x=0;x<n;x++)halfs[A[x][x]].set(x);}
string show(const vector<int>&P){string r;for(int x:P){auto c=dec(x);r+="(";for(int i=0;i<rk;i++)r+=(i?",":"")+to_string(c[i]);r+=")";}return r;}
struct St{int k;u8 p[32];B D,c;};
inline void add(const St&s,int z,St&t){ // t = s + z
 t=s;t.p[t.k++]=z;B ex;ex.set(z);
 for(int w=0;w<4;w++){u64 m=s.D.w[w];while(m){int d=w*64+__builtin_ctzll(m);m&=m-1;ex.set(A[z][d]);}}
 for(int i=0;i<s.k;i++){int p=s.p[i],d=S_[z][p],e=S_[p][z];t.D.set(d);t.D.set(e);
  for(int j=0;j<t.k;j++){ex.set(A[t.p[j]][d]);ex.set(A[t.p[j]][e]);}ex.orr(halfs[A[z][p]]);}
 t.c.andn(ex);}
St empty(){St s;s.k=0;for(int i=0;i<n;i++)s.c.set(i);return s;}
mt19937_64 rng(1);
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
// ---------- group
typedef array<u8,256> Pm;
Pm idp(){Pm p;for(int i=0;i<256;i++)p[i]=i;return p;}
Pm mul(const Pm&a,const Pm&b){Pm r;for(int i=0;i<256;i++)r[i]=a[b[i]];return r;} // a after b
Pm inv(const Pm&a){Pm r;for(int i=0;i<256;i++)r[a[i]]=i;return r;}
vector<Pm> affgens(){vector<Pm> g;auto lin=[&](vector<vector<int>> im){Pm p=idp();for(int x=0;x<n;x++){auto c=dec(x);vector<int> y(rk,0);for(int i=0;i<rk;i++)for(int j=0;j<rk;j++)y[j]+=c[i]*im[i][j];p[x]=enc(y);}
   vector<char> seen(n,0);for(int x=0;x<n;x++)seen[p[x]]=1;for(char c:seen)if(!c){puts("BAD PERM");exit(1);}
   for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(p[A[a][b]]!=A[p[a]][p[b]]){puts("BAD HOM");exit(1);}g.push_back(p);};
 vector<vector<int>> I(rk,vector<int>(rk,0));for(int i=0;i<rk;i++)I[i][i]=1;
 for(int i=0;i<rk;i++){if(ty[i]>2){auto M=I;M[i][i]=-1;lin(M);}if(ty[i]>4){auto M=I;M[i][i]=5;lin(M);}
  for(int j=0;j<rk;j++)if(i!=j){auto M=I;M[i][j]=ty[j]>ty[i]?ty[j]/ty[i]:1;lin(M);}}
 for(int i=0;i<rk;i++){vector<int>e(rk,0);e[i]=1;int z=enc(e);Pm p=idp();for(int x=0;x<n;x++)p[x]=A[x][z];g.push_back(p);}
 return g;}
struct Rnd{vector<Pm> v;Pm acc;Rnd(const vector<Pm>&g){v=g;while(v.size()<10)v.push_back(g[rng()%g.size()]);acc=idp();for(int i=0;i<60;i++)next();}
 Pm next(){int i=rng()%v.size(),j;do j=rng()%v.size();while(j==i);v[i]=(rng()&1)?mul(v[i],v[j]):mul(v[j],v[i]);acc=mul(acc,v[i]);return acc;}};
bool isid(const Pm&p){for(int i=0;i<n;i++)if(p[i]!=i)return false;return true;}
vector<Pm> stab(const vector<Pm>&K,int r){if(K.empty())return K;vector<int> q{r};vector<Pm> tr(n);vector<char> in(n,0);in[r]=1;tr[r]=idp();
 for(size_t h=0;h<q.size();h++)for(auto&g:K){int y=g[q[h]];if(!in[y]){in[y]=1;tr[y]=mul(g,tr[q[h]]);q.push_back(y);}}
 Rnd R(K);vector<Pm> out;for(int i=0;i<14;i++){Pm g=R.next();Pm h=mul(inv(tr[g[r]]),g);if(h[r]!=r){puts("BAD STAB");exit(1);}if(!isid(h))out.push_back(h);}
 return out;}
// ---------- prove
int N,L=6,nq;double tmax=1e18,t0;u64 nodes=0;vector<int> cls;vector<B> mask;vector<int> sol;bool timeout=false;
bool pick(const St&s,const int*r,int&bq){ // choose class; false if infeasible
 double best=1e300;bq=-1;for(int q=0;q<nq;q++)if(r[q]>0){int c=cntand(s.c,mask[q]);if(c<r[q])return false;double v=1;for(int i=0;i<r[q];i++)v=v*(c-i)/(i+1);v=pow(v,1.0/r[q])*(c-r[q]+1>0?1:1);double w=c-r[q]+1;(void)v;if(w<best){best=w;bq=q;}}
 return true;}
bool dfs(const St&s0,int*r,int need,const vector<Pm>&K,int lev){
 nodes++;if((nodes&0x3fff)==0&&now()-t0>tmax){timeout=true;return false;}
 if(need==0){sol.assign(s0.p,s0.p+s0.k);return true;}
 St s=s0;int q;if(!pick(s,r,q))return false;
 if(need==1){B x=s.c&mask[q];for(int i=0;i<n;i++)if(x.get(i)){sol.assign(s.p,s.p+s.k);sol.push_back(i);return true;}}
 St t;
 if(!K.empty()&&lev<L){
  vector<char> seen(n,0);vector<vector<int>> orb;
  for(int x=0;x<n;x++)if(cls[x]==q&&s.c.get(x)&&!seen[x]){vector<int> o{x};seen[x]=1;for(size_t h=0;h<o.size();h++)for(auto&g:K){int y=g[o[h]];if(!seen[y]){seen[y]=1;o.push_back(y);if(!s.c.get(y)){puts("BAD ORBIT");exit(1);}}}orb.push_back(o);}
  sort(orb.begin(),orb.end(),[](auto&a,auto&b){return a.size()>b.size();});
  for(auto&o:orb){int x=o[0];add(s,x,t);r[q]--;bool ok=dfs(t,r,need-1,stab(K,x),lev+1);r[q]++;if(ok)return true;if(timeout)return false;for(int y:o)s.c.clr(y);if(cntand(s.c,mask[q])<r[q])return false;}
  return false;}
 static const vector<Pm> none;B x=s.c&mask[q];int c=x.cnt();
 for(int w=0;w<4;w++)while(x.w[w]){int i=w*64+__builtin_ctzll(x.w[w]);x.w[w]&=x.w[w]-1;if(c<r[q])return false;add(s,i,t);r[q]--;bool ok=dfs(t,r,need-1,none,lev+1);r[q]++;if(ok)return true;if(timeout)return false;s.c.clr(i);c--;}
 return false;}
int main(int ac,char**av){setvbuf(stdout,0,_IOLBF,0);string mode=av[1];init(av[2]);t0=now();
 int t=0;for(int x=1;x<n;x++)if(A[x][x]==0)t++;int bd=1;while((bd+1)*bd<=n-1+t)bd++;
 if(mode=="heur"){double T=atof(av[3]);rng.seed(atoi(av[4]));vector<int> best,P;double tb=0;u64 it=0;
  while(now()-t0<T&&(int)best.size()<bd){it++;St s=empty();for(int x:P){St u;add(s,x,u);s=u;}
   while(true){vector<int> c;for(int i=0;i<n;i++)if(s.c.get(i))c.push_back(i);if(c.empty())break;St bs;int bc=-1;int tr=min<int>(c.size(),(rng()%3==0)?2:12);for(int i=0;i<tr;i++){St u;add(s,c[rng()%c.size()],u);int v=u.c.cnt();if(v>bc){bc=v;bs=u;}}s=bs;}
   static int cur=0;static vector<int> keep;if(s.k>=cur||rng()%200==0){cur=s.k;keep.assign(s.p,s.p+s.k);}
   if(s.k>(int)best.size()){best.assign(s.p,s.p+s.k);tb=now()-t0;}
   P=keep;int rem=1+rng()%5;if(rng()%3000==0)rem=99;if(rem==99)cur=0;while(rem--&&!P.empty()){swap(P[rng()%P.size()],P.back());P.pop_back();}}
  printf("HEUR %s n=%d t=%d bound=%d found=%zu at=%.1fs iters=%llu set=%s\n",av[2],n,t,bd,best.size(),tb,it,show(best).c_str());return 0;}
 if(mode=="brute"){ // directly: for each subset (0 in it, increasing), test the definition on the new element
  int best=0;u64 cn=0;vector<int> P{0},bs;function<void(int)> go=[&](int st){cn++;if((int)P.size()>best){best=P.size();bs=P;}
   for(int z=st;z<n;z++){P.push_back(z);bool ok=true;int k=P.size();
     for(int a=0;a<k&&ok;a++)for(int b=a;b<k&&ok;b++)for(int c=0;c<k&&ok;c++)for(int d=c;d<k;d++){if(a!=k-1&&b!=k-1&&c!=k-1&&d!=k-1)continue;if(A[P[a]][P[b]]==A[P[c]][P[d]]&&!(a==c&&b==d)&&!(a==b&&c==d)){ok=false;break;}}
     if(ok)go(z+1);P.pop_back();}};
  go(1);printf("BRUTE %s n=%d t=%d bound=%d max=%d nodes=%llu set=%s\n",av[2],n,t,bd,best,cn,show(bs).c_str());return 0;}
 N=atoi(av[3]);auto qt=parse(av[4]);if(ac>5)L=atoi(av[5]);if(ac>6)tmax=atof(av[6]);
 nq=1;for(int a:qt)nq*=a;cls.resize(n);mask.resize(nq);vector<int> repq(nq);
 for(int x=0;x<n;x++){auto c=dec(x);int y=0;for(int i=rk-1;i>=0;i--)y=y*qt[i]+c[i]%qt[i];cls[x]=y;mask[y].set(x);repq[y]=x;}
 vector<int> cap(nq,0);for(int x=1;x<n;x++)cap[cls[x]]+=A[x][x]==0?2:1;
 vector<vector<int>> qs(nq,vector<int>(nq)),qa=qs;for(int a=0;a<nq;a++)for(int b=0;b<nq;b++){qs[a][b]=cls[S_[repq[a]][repq[b]]];qa[a][b]=cls[A[repq[a]][repq[b]]];}
 // generators of the affine group that act on Q (all must; keep those that do)
 vector<Pm> G0=affgens(),G;vector<vector<int>> Gq;for(auto&g:G0){vector<int> h(nq,-1);bool ok=true;for(int x=0;x<n;x++){int a=cls[x],b=cls[g[x]];if(h[a]<0)h[a]=b;else if(h[a]!=b)ok=false;}if(ok){G.push_back(g);Gq.push_back(h);}}
 // distributions with m[0]=max
 vector<string> lists;u64 lc=0;{vector<int> m(nq,0),ac_(nq,0);ac_[0]=0;
  function<void(int,int)> go=[&](int q,int left){if(q==nq){if(left==0)lists.push_back(string(m.begin(),m.end()));return;}
   if(lists.size()>30000000||((++lc&0xffff)==0&&now()-t0>tmax)){puts("TOO MANY LISTS");exit(1);}
   if(q>0&&left>(nq-q)*m[0])return;
   for(int v=(q==0?left:min(left,m[0]));v>=0;v--){auto sv=ac_;m[q]=v;bool ok=true;ac_[0]+=v*(v-1);for(int p=0;p<q;p++)if(m[p]){ac_[qs[q][p]]+=v*m[p];ac_[qs[p][q]]+=v*m[p];}
    for(int d=0;d<nq;d++)if(ac_[d]>cap[d]){ok=false;break;}
    if(ok)go(q+1,left-v);ac_=sv;}m[q]=0;};go(0,N);}
 printf("lists(m0=max)=%zu  gens=%zu/%zu t=%.1f\n",lists.size(),G.size(),G0.size(),now()-t0);
 unordered_set<string> vis;int cls_no=0;u64 tot=0;bool found=false;
 struct Job{string m;vector<Pm> K;};vector<Job> jobs;
 for(auto&m:lists)if(!vis.count(m)){unordered_map<string,pair<int,int>> par;vector<string> o{m};par[m]={-1,-1};vis.insert(m);
   auto act=[&](int gi,const string&a){string b(nq,0);for(int q=0;q<nq;q++)b[Gq[gi][q]]=a[q];return b;};
   for(size_t h=0;h<o.size();h++)for(size_t gi=0;gi<G.size();gi++){string b=act(gi,o[h]);if(!par.count(b)){par[b]={(int)h,(int)gi};if(b[0]==m[0])vis.insert(b);o.push_back(b);}}
   Job J;J.m=m;Rnd R(G);for(int i=0;i<14;i++){Pm g=R.next();string b(nq,0);for(int x=0;x<n;x++)b[cls[g[x]]]=m[cls[x]];
     Pm h=g;string c=b;while(true){auto pr=par.at(c);if(pr.first<0)break;Pm iv=inv(G[pr.second]);h=mul(iv,h);c=o[pr.first];}
     for(int x=0;x<n;x++)if(m[cls[h[x]]]!=m[cls[x]]){puts("BAD MSTAB");exit(1);}
     if(!isid(h))J.K.push_back(h);}
   jobs.push_back(J);if((jobs.size()&63)==0&&now()-t0>3*tmax){puts("TOO MANY CLASSES");exit(1);}}
 printf("classes of lists=%zu t=%.1f\n",jobs.size(),now()-t0);
 int part=0,parts=1;if(ac>8){part=atoi(av[7]);parts=atoi(av[8]);} {mt19937_64 fix(7);shuffle(jobs.begin(),jobs.end(),fix);} double tj=now();int done=0;
 for(size_t ji=0;ji<jobs.size();ji++){auto&J=jobs[ji];if((int)(ji%parts)!=part)continue;cls_no++;u64 b=nodes;double tt=now();vector<int> r(J.m.begin(),J.m.end());bool ok=dfs(empty(),r.data(),N,J.K,0);
  if(now()-tt>5||ok||timeout||jobs.size()<=30){printf(" list %d/%zu [",cls_no,jobs.size());for(char c:J.m)printf("%d ",c);printf("] nodes=%llu %.1fs %s\n",nodes-b,now()-tt,ok?"FOUND":timeout?"TIMEOUT":"none");}
  if(ok){found=true;break;}if(timeout)break;done++;}
 printf("EST %s N=%d Q=%s done=%d/%zu searchtime=%.1f extrapolated=%.0f\n",av[2],N,av[4],done,jobs.size()/parts,now()-tj,(now()-tj)/max(done,1)*(jobs.size()/parts));
 printf("PROVE %s N=%d Q=%s result=%s nodes=%llu time=%.1f lists=%zu set=%s\n",av[2],N,av[4],found?"FOUND":timeout?"TIMEOUT":"NONE",nodes,now()-t0,jobs.size(),show(sol).c_str());}
