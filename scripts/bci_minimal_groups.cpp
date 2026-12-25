// Groups that are minimal for the order of Muzychuk (notes/problems/bci-4m-dihedral-step.md,
// section 2.3), found and certified by brute force, and their chains of block systems.
//
// F <= G is "below" G when every regular cyclic subgroup of G has a conjugate, by an element of G,
// inside F; that is, when F meets every G-class of regular cyclic subgroups. From a group H holding an
// n-cycle, the script goes down to a smaller subgroup with one member of each class as long as it
// finds one. "certified": every choice of one member of each class (the first fixed, up to
// conjugation) generates the whole group, so the group is minimal. Then it says whether the orbits of
// the subgroups of a regular cyclic group form a chain of block systems with the largest prime at the
// smallest blocks ("desc-chain") or with the smallest prime there ("asc-chain"), and, below order
// 20000, whether the group is solvable (NONSOLV: it is not). A certified group without a desc-chain would
// contradict the cited theorem as we state it; it is printed as COUNTEREXAMPLE.
//
// Build and run:
//     g++ -O2 -o out/bci_minimal scripts/bci_minimal_groups.cpp
//     out/bci_minimal named                   # about 10 s: wreath products, Hol(Z_n), PGL(2,q), ...
//     out/bci_minimal all N CAP               # every <c, c'>, c = +1, c' an N-cycle (N = 6)
//     out/bci_minimal rnd N CAP SECONDS GENS SEED   # <c, GENS random N-cycles that keep blocks>
// CAP: larger groups are skipped. Written by the second referee of the note. A test of the content of
// the cited theorem on examples, not a proof.
#include <bits/stdc++.h>
using namespace std; typedef unsigned char B;
int n; typedef array<B,32> P; mt19937 rng(7);
struct Hs{size_t operator()(const P&p)const{unsigned long long h=1469598103934665603ULL;for(int i=0;i<n;i++)h=(h^p[i])*1099511628211ULL;return h^(h>>29);}};
P id(){P r{};for(int i=0;i<n;i++)r[i]=i;return r;}
P mul(const P&a,const P&b){P r{};for(int i=0;i<n;i++)r[i]=a[b[i]];return r;}
P inv(const P&a){P r{};for(int i=0;i<n;i++)r[a[i]]=i;return r;}
P pw(const P&a,int k){P r=id();while(k--)r=mul(a,r);return r;}
bool ncyc(const P&a){int y=0,k=0;do{y=a[y];k++;}while(y);return k==n;}
typedef unordered_set<P,Hs> S;
bool gen(const vector<P>&g,vector<P>&el,size_t cap){S s;el.clear();P e=id();s.insert(e);el.push_back(e);
 for(size_t i=0;i<el.size();i++)for(auto&x:g){P y=mul(x,el[i]);if(s.insert(y).second){el.push_back(y);if(el.size()>cap)return false;}}return true;}
P can(const P&c){P b=c,g=c;for(int e=2;e<n;e++){g=mul(c,g);if(__gcd(e,n)==1&&g<b)b=g;}return b;}
vector<int> primes(int m){vector<int>r;for(int p=2;m>1;p++)while(m%p==0){r.push_back(p);m/=p;}return r;}
bool isBlock(const vector<P>&g,const P&c,int k){P u=pw(c,n/k);vector<int>l(n,-1);int t=0;for(int i=0;i<n;i++)if(l[i]<0){int y=i;do{l[y]=t;y=u[y];}while(y!=i);t++;}
 for(auto&x:g){vector<int>m(t,-1);for(int i=0;i<n;i++){int&a=m[l[i]];if(a<0)a=l[x[i]];else if(a!=l[x[i]])return false;}}return true;}
bool chain(const vector<P>&g,const P&c,bool desc){auto q=primes(n);if(desc)reverse(q.begin(),q.end());int k=1;for(int p:q){k*=p;if(!isBlock(g,c,k))return false;}return true;}
vector<vector<P>> classes(const vector<P>&g,const vector<P>&el){vector<vector<P>>r;S seen;for(auto&x:el)if(ncyc(x)){P k=can(x);if(!seen.insert(k).second)continue;vector<P>c{k};for(size_t i=0;i<c.size();i++)for(auto&h:g){P y=can(mul(h,mul(c[i],inv(h))));if(seen.insert(y).second)c.push_back(y);}r.push_back(c);}
 sort(r.begin(),r.end(),[](auto&a,auto&b){return a.size()>b.size();});return r;}
map<string,long long> st;
bool solvable(vector<P> g){vector<P>el;gen(g,el,2000000);size_t o=el.size();while(o>1){ // derived: normal closure of commutators
  vector<P>d;for(auto&a:g)for(auto&b:g){P c=mul(mul(a,b),mul(inv(a),inv(b)));if(c!=id())d.push_back(c);} 
  if(d.empty())return true; vector<P>e2;gen(d,e2,2000000);S s(e2.begin(),e2.end());bool ch=true;while(ch){ch=false;for(size_t i=0;i<d.size()&&!ch;i++)for(auto&h:g){P y=mul(h,mul(d[i],inv(h)));if(!s.count(y)){d.push_back(y);gen(d,e2,2000000);s=S(e2.begin(),e2.end());ch=true;break;}}}
  if(e2.size()==o)return false;o=e2.size();g=d;}return true;}
void test(vector<P> g,const string&name,size_t cap,int runs,bool verbose){vector<P>el;if(!gen(g,el,cap)){st[name+" H over cap"]++;return;}
 size_t oH=el.size();size_t nH=classes(g,el).size();if(!nH){st[name+" no regular cyclic"]++;return;}
 set<string> res;
 for(int run=0;run<runs;run++){vector<P>mg=g,me=el;bool cert=false;while(true){auto cl=classes(mg,me);size_t o=me.size();double pr=1;for(size_t i=1;i<cl.size();i++)pr*=cl[i].size();
   vector<P>t,te;bool red=false;auto tr=[&](vector<P>&t){if(!gen(t,te,o-1))return false;return te.size()<o;};
   if(o==(size_t)n){cert=true;break;}
   for(int k=0;k<60&&!red;k++){t.clear();for(auto&c:cl)t.push_back(c[rng()%c.size()]);red=tr(t);}
   if(!red&&pr*o<3e8){vector<size_t>ix(cl.size(),0);while(!red){t.clear();for(size_t i=0;i<cl.size();i++)t.push_back(cl[i][ix[i]]);if(tr(t)){red=true;break;}size_t i=1;for(;i<cl.size();i++){if(++ix[i]<cl[i].size())break;ix[i]=0;}if(i>=cl.size())break;}if(!red)cert=true;}
   if(red){mg=t;me=te;continue;}break;}
  auto cl=classes(mg,me);bool d=chain(mg,cl[0][0],true),a=chain(mg,cl[0][0],false);
  bool small=me.size()<20000,sol=small&&solvable(mg);
  string r="|M|="+to_string(me.size())+" classes="+to_string(cl.size())+(cert?" certified-minimal":" NOT-certified")+(d?" chain-largest-first:yes":" chain-largest-first:NO")+(a?" smallest-first:yes":" smallest-first:no")+(small?(sol?" solvable":" NONSOLV"):"");
  res.insert(r);
  if(!d&&cert){st["*** COUNTEREXAMPLE "+name]++;for(auto&x:mg){for(int i=0;i<n;i++)printf("%d ",x[i]);puts("");}}
  if(!d&&!cert)st["uncertified no-chain "+name]++;
  st["n="+to_string(n)+(cert?" cert":" uncert")+(d?" desc-chain":" NO-desc")+(a?" asc-chain":" no-asc")+(cl.size()>1?" multi-class":" single")+(small?(sol?" solvable":" NONSOLV"):"")]++;
 }
 if(verbose){printf("%s |H|=%zu regcyc classes=%zu\n",name.c_str(),oH,nH);for(auto&s:res)printf("    %s\n",s.c_str());fflush(stdout);}
}
P shuffleP(int m){P r{};for(int i=0;i<m;i++)r[i]=i;for(int i=m-1;i>0;i--)swap(r[i],r[rng()%(i+1)]);return r;}
vector<P> wreath(int m,int l){ // S_m wr S_l, block i = {i*m..}
 vector<P>g;P a=id(),b=id();for(int j=0;j<m;j++)a[j]=(j+1)%m;swap(b[0],b[1]);P c=id(),d=id();for(int i=0;i<l;i++)for(int j=0;j<m;j++){c[i*m+j]=((i+1)%l)*m+j;int k=i==0?1:i==1?0:i;d[i*m+j]=k*m+j;}g={a,b,c,d};return g;}
P shiftP(){P r{};for(int i=0;i<n;i++)r[i]=(i+1)%n;return r;}
// random n-cycle respecting random chain of blocks with affine/any maps
P blockcyc(){ while(true){ // random composition of divisor-type maps then conj of shift
  P f=id();int t=1+rng()%3;while(t--){vector<int>ds;for(int d=2;d<n;d++)if(n%d==0)ds.push_back(d);int d=ds[rng()%ds.size()],q=n/d;P h=id();
   if(rng()%3==0){P pi=shuffleP(d);for(int x=0;x<n;x++)h[x]=pi[x%d]+d*(x/d);}
   else {vector<int>u,v;for(int i=0;i<d;i++){int a;do a=1+rng()%q;while(__gcd(a,q)!=1);u.push_back(rng()%2?a:1);v.push_back(rng()%q);}for(int x=0;x<n;x++){int i=x%d,j=x/d;h[x]=i+d*((u[i]*j+v[i])%q);}}
   f=mul(h,f);}
  P c=mul(f,mul(shiftP(),inv(f)));return c;}}
int main(int c,char**v){
 if(c<2){puts("usage: bci_minimal named | all N CAP | rnd N CAP SECONDS GENS SEED");return 1;}
 string m=v[1];
 if(m=="named"){
  struct W{int m,l;};for(W w:{W{2,3},W{3,2},W{2,4},W{4,2},W{3,3},W{2,5},W{5,2},W{3,4},W{4,3},W{2,6}}){n=w.m*w.l;test(wreath(w.m,w.l),"S"+to_string(w.m)+"wrS"+to_string(w.l),200000,4,true);}
  for(int N:{6,8,9,10,12,14,15,16,18}){n=N;vector<P>g{shiftP()};for(int u=2;u<n;u++)if(__gcd(u,n)==1){P r{};for(int x=0;x<n;x++)r[x]=x*u%n;g.push_back(r);}test(g,"Hol(Z"+to_string(n)+")",200000,4,true);}
  // PGL(2,q) q prime
  for(int q:{5,7,11,17,23}){n=q+1;auto iv=[&](int a){for(int b=1;b<q;b++)if(a*b%q==1)return b;return 0;};P t=id(),i=id(),s=id();int gr=0;for(int a=2;a<q&&!gr;a++){int o=1,x=a;while(x!=1){x=x*a%q;o++;}if(o==q-1)gr=a;}for(int x=0;x<q;x++){t[x]=(x+1)%q;s[x]=x*gr%q;i[x]=x?iv(x):q;}i[q]=0;test({t,i,s},"PGL(2,"+to_string(q)+")",200000,3,true);}
  // PGammaL(2,8)
  {n=9;auto mf=[](int a,int b){int r=0;for(;b;b>>=1){if(b&1)r^=a;a<<=1;if(a&8)a^=11;}return r;};P t=id(),s=id(),i=id(),f=id();for(int x=0;x<8;x++){t[x]=x^1;s[x]=mf(x,2);f[x]=mf(x,x);i[x]=8;for(int y=1;y<8;y++)if(mf(x,y)==1)i[x]=y;}i[8]=0;test({t,s,i},"PSL(2,8)",200000,3,true);test({t,s,i,f},"PGammaL(2,8)",200000,3,true);}
  // PGammaL(2,9) : F9=F3[i]
  {n=10;auto mf=[](int a,int b){int a0=a%3,a1=a/3,b0=b%3,b1=b/3;return (a0*b0+2*a1*b1)%3+3*((a0*b1+a1*b0)%3);};auto ad=[](int a,int b){return (a%3+b%3)%3+3*((a/3+b/3)%3);};P t=id(),t2=id(),s=id(),i=id(),f=id();for(int x=0;x<9;x++){t[x]=ad(x,1);t2[x]=ad(x,3);s[x]=mf(x,4);f[x]=mf(x,mf(x,x));i[x]=9;for(int y=1;y<9;y++)if(mf(x,y)==1)i[x]=y;}i[9]=0;test({t,t2,s,i},"PGL(2,9)",200000,3,true);test({t,t2,s,i,f},"PGammaL(2,9)",200000,3,true);}
  // S_n small, A_9
  n=6;{P a=shiftP(),b=id();swap(b[0],b[1]);test({a,b},"S6",200000,2,true);}
  n=9;{P a=shiftP(),b=id();b[0]=1;b[1]=2;b[2]=0;test({a,b},"A9",200000,2,true);}
 } else if(m=="all"){ // all n-cycles c' : H=<c,c'>
  n=atoi(v[2]);size_t cap=atoi(v[3]);vector<int>a(n-1);iota(a.begin(),a.end(),1);S done;do{P d{};int p=0;for(int x:a){d[p]=x;p=x;}d[p]=0;P k=can(d);if(!done.insert(k).second)continue;test({shiftP(),d},"all"+to_string(n),cap,1,false);}while(next_permutation(a.begin(),a.end()));
 } else { n=atoi(v[2]);size_t cap=atoi(v[3]);int secs=atoi(v[4]);int gens=atoi(v[5]);rng.seed(atoi(v[6]));auto t0=time(0);while(time(0)-t0<secs){vector<P>g{shiftP()};for(int i=0;i<gens;i++)g.push_back(blockcyc());test(g,"rnd"+to_string(n),cap,1,false);} }
 for(auto&x:st)printf("%s: %lld\n",x.first.c_str(),x.second);
}
