// Second program, written apart from `scripts/sidon_two_group_max.cpp`, for the largest Sidon sets, in
// the sense of Babai and Sos, of the abelian 2-groups of order at most 256: a complete search for a set
// of N elements, through the lists of numbers of elements in the classes of a quotient G/H that pass
// the count of pairs (`notes/problems/green31-above-cube-root.md`, "The other direction").
//
//   g++ -O2 -march=native -o sidon_two_group_max2 scripts/sidon_two_group_max2.cpp
//   sidon_two_group_max2 FACTORS QUOT N MODE [shard nshards seconds]
//   FACTORS, for example 8,4,2; QUOT, for example 2,2,2 (q_i divides n_i, 1 allowed)
//   MODE: prove (stops at the first set) | find (random order) | count (all sets, no symmetry) |
//         closure (all sets, with symmetry, closed under the affine maps at the end)
//   environment: RATIO=r (symmetry is dropped when orbits average fewer than r candidates),
//   START=s (resume at list s), DEAD=1 (an optional test, not used for the results)
#include <bits/stdc++.h>
#include <immintrin.h>
#pragma GCC target("avx2")
using namespace std; typedef uint8_t u8; typedef uint64_t u64;
struct alignas(32) B{u64 w[4]={0,0,0,0}; void s(int i){w[i>>6]|=1ull<<(i&63);} void r(int i){w[i>>6]&=~(1ull<<(i&63));} bool t(int i)const{return w[i>>6]>>(i&63)&1;}};
typedef array<u8,256> Pm;
int g,k,N; vector<int> n,q; u8 add_[256][256],sub_[256][256],cls[256],kadd[16][16]; B half_[256],cm[16];
u64 nodes=0,symn=0; int mode; mt19937_64 rng(1); double tlim=1e18; bool stop=false,timeout_=false; u64 cap=~0ull; vector<vector<u8>> sols; u64 cnt=0;
clock_t t0; double el(){return double(clock()-t0)/CLOCKS_PER_SEC;}
u8 P[40]; int np=0; 
B ban; int banx=-1; // differences banned inside class banx
inline int cnt4(const B&a,const B&b){int c=0;for(int i=0;i<4;i++)c+=__builtin_popcountll(a.w[i]&b.w[i]);return c;}
void found(){cnt++; if(mode==2)return; sols.push_back(vector<u8>(P,P+np)); if(mode!=3)stop=true;}
struct Sv{int np;B pb,sb,db;}; B PB,SB,DB;
struct Tr{int c;__m256i m1[8],m2[8],i1[8],j1[8],i2[8],j2[8];__m128i b1[8],e1[8],b2[8],e2[8];int full[8];}; Tr*TR; int neg_[256];
inline __m256i L(const B&b){return _mm256_load_si256((const __m256i*)b.w);} inline void St(B&b,__m256i v){_mm256_store_si256((__m256i*)b.w,v);}
inline __m256i rot(__m256i v,__m256i i,__m256i j,__m128i b,__m128i e){return _mm256_or_si256(_mm256_sll_epi64(_mm256_permutevar8x32_epi32(v,i),b),_mm256_srl_epi64(_mm256_permutevar8x32_epi32(v,j),e));}
inline __m256i trans(__m256i v,int z){const Tr&t=TR[z];for(int k=0;k<t.c;k++){if(t.full[k])v=rot(v,t.i1[k],t.j1[k],t.b1[k],t.e1[k]);else v=_mm256_or_si256(rot(_mm256_and_si256(v,t.m1[k]),t.i1[k],t.j1[k],t.b1[k],t.e1[k]),rot(_mm256_and_si256(v,t.m2[k]),t.i2[k],t.j2[k],t.b2[k],t.e2[k]));}return v;}
__m256i widx(int w){int r[8];for(int i=0;i<4;i++){int f=((i-w)%4+4)%4;r[2*i]=2*f;r[2*i+1]=2*f+1;}return _mm256_loadu_si256((__m256i*)r);}
void mktrans(){TR=new(std::align_val_t(32)) Tr[g];for(int z=0;z<g;z++){Tr&t=TR[z];t.c=0;int st=1,x=z;for(int f:n){int a=x%f;x/=f;if(a){int k=t.c++;B m1,m2;for(int i=0;i<g;i++)((i/st%f)+a<f?m1:m2).s(i);t.m1[k]=L(m1);t.m2[k]=L(m2);
  int s1=a*st,s2=((256-(f-a)*st)%256+256)%256;t.full[k]=s1==s2;t.i1[k]=widx(s1>>6);t.j1[k]=widx((s1>>6)+1);t.b1[k]=_mm_cvtsi32_si128(s1&63);t.e1[k]=_mm_cvtsi32_si128(64-(s1&63));
  t.i2[k]=widx(s2>>6);t.j2[k]=widx((s2>>6)+1);t.b2[k]=_mm_cvtsi32_si128(s2&63);t.e2[k]=_mm_cvtsi32_si128(64-(s2&63));}st*=f;}neg_[z]=sub_[0][z];}
 for(int z=0;z<g;z++)for(int i=0;i<g;i++){B b,o;b.s(i);St(o,trans(L(b),z));for(int j=0;j<256;j++)if(o.t(j)!=(j==add_[i][z]))abort();}}
inline Sv push(int z,const B&c,B&o){ Sv v{np,PB,SB,DB}; __m256i K=trans(L(SB),neg_[z]);
 for(int i=0;i<np;i++){K=_mm256_or_si256(K,L(half_[add_[P[i]][z]]));DB.s(sub_[P[i]][z]);DB.s(sub_[z][P[i]]);}
 K=_mm256_or_si256(K,trans(L(DB),z)); St(SB,_mm256_or_si256(L(SB),trans(L(PB),z))); SB.s(add_[z][z]); PB.s(z);P[np++]=z;
 St(o,_mm256_andnot_si256(K,L(c))); o.r(z);for(int i=0;i<np-1;i++)o.r(P[i]);
 if(banx>=0&&cls[z]==banx)St(o,_mm256_andnot_si256(_mm256_and_si256(trans(L(ban),z),L(cm[banx])),L(o)));
 return v;}
inline void pop(const Sv&v){np=v.np;PB=v.pb;SB=v.sb;DB=v.db;}
// Dead differences: d is alive when used in P or realised by a pair of P+candidates containing a candidate. Each class c of G/H needs tot[c] ordered pairs.
int capK[16],tot[16],useDead=0,deadmax=60; u64 deadcut=0; B capB2; // capB2 = elements of order 2
inline bool dead(const B&c,int nc){ if(nc>deadmax)return false; __m256i A=L(DB); __m256i C=L(c);
 for(int i=0;i<np;i++)A=_mm256_or_si256(A,trans(C,neg_[P[i]]));
 // pairs candidate-candidate
 for(int j=0;j<4;j++)for(u64 b=c.w[j];b;b&=b-1)A=_mm256_or_si256(A,trans(C,neg_[j*64+__builtin_ctzll(b)]));
 B a;St(a,A);
 // close under negation: only candidate minus P was taken
 B f=a;for(int j=0;j<4;j++)for(u64 b=a.w[j];b;b&=b-1)f.s(neg_[j*64+__builtin_ctzll(b)]); f.r(0);
 for(int x=0;x<k;x++)if(cnt4(f,cm[x])+__builtin_popcountll(f.w[0]&cm[x].w[0]&capB2.w[0])+__builtin_popcountll(f.w[1]&cm[x].w[1]&capB2.w[1])+__builtin_popcountll(f.w[2]&cm[x].w[2]&capB2.w[2])+__builtin_popcountll(f.w[3]&cm[x].w[3]&capB2.w[3])<tot[x]){deadcut++;return true;}
 return false;}
// class with least (candidates-need+1); -1 if impossible
inline int pick(const B&c,const int*need){int b=-1,bv=1<<30;for(int x=0;x<k;x++)if(need[x]){int v=cnt4(c,cm[x])-need[x]+1;if(v<=0)return -1;if(v<bv){bv=v;b=x;}}return b;}
int deadrem=3;
void fast(B c,int*need,int rem){
 if(rem==0){found();return;} nodes++; if((nodes&0xfffff)==0&&el()>tlim){timeout_=stop=true;} if(nodes>cap)stop=true; if(stop)return;
 int x=pick(c,need); if(x<0)return; if(rem==1){for(int j=0;j<4;j++)for(u64 b=c.w[j]&cm[x].w[j];b;b&=b-1){P[np++]=j*64+__builtin_ctzll(b);found();np--;if(stop)return;}return;}
 if(useDead&&rem>=deadrem&&dead(c,__builtin_popcountll(c.w[0])+__builtin_popcountll(c.w[1])+__builtin_popcountll(c.w[2])+__builtin_popcountll(c.w[3])))return; int left=cnt4(c,cm[x]); int rot=mode==1?rng()&3:0;
 for(int jj=0;jj<4;jj++){int j=(jj+rot)&3; for(u64 b=c.w[j]&cm[x].w[j];b;b&=b-1){ if(left<need[x])return; int z=j*64+__builtin_ctzll(b);
  B o;Sv v=push(z,c,o);need[x]--;fast(o,need,rem-1);need[x]++;pop(v);if(stop)return;c.r(z);left--;}}
}
Pm mul(const Pm&a,const Pm&b){Pm r{};for(int i=0;i<g;i++)r[i]=b[a[i]];return r;} // first a then b
Pm inv(const Pm&a){Pm r{};for(int i=0;i<g;i++)r[a[i]]=i;return r;}
Pm idp(){Pm r{};for(int i=0;i<g;i++)r[i]=i;return r;}
struct Rnd{vector<Pm>s;Pm a;Rnd(const vector<Pm>&G){s=G;while(s.size()<10)s.push_back(G[rng()%G.size()]);a=idp();for(int i=0;i<50;i++)next();}
 Pm next(){int i=rng()%s.size(),j;do j=rng()%s.size();while(j==i);s[i]=rng()&1?mul(s[i],s[j]):mul(s[j],s[i]);a=mul(a,s[i]);return a;}};
void addgen(vector<Pm>&r,const Pm&p){if(p==idp())return;for(auto&x:r)if(x==p)return;r.push_back(p);}
vector<Pm> stabpt(const vector<Pm>&G,int z){vector<Pm>r;if(G.empty())return r;
 vector<int>seen(g,-1);vector<Pm>tr;vector<int>orb;seen[z]=0;tr.push_back(idp());orb.push_back(z);
 for(size_t i=0;i<orb.size();i++)for(auto&h:G){int y=h[orb[i]];if(seen[y]<0){seen[y]=orb.size();orb.push_back(y);tr.push_back(mul(tr[i],h));}}
 Rnd R(G);for(int i=0;i<24;i++){Pm a=R.next();Pm s=mul(a,inv(tr[seen[a[z]]]));if(s[z]!=z)abort();addgen(r,s);}return r;}
B orbit(const vector<Pm>&G,int z){B o;o.s(z);vector<int>v{z};for(size_t i=0;i<v.size();i++)for(auto&h:G){int y=h[v[i]];if(!o.t(y)){o.s(y);v.push_back(y);}}return o;}
double ratio_=0; int symd=99,symc=0;
void sym(B c,int*need,int rem,const vector<Pm>&G,int force){
 if((G.empty()||np>=symd||cnt4(c,c)<symc)&&force<0){fast(c,need,rem);return;} if(rem==0){found();return;} if(ratio_>1&&force<0&&np>=2){int cc=cnt4(c,c),no=0;B l=c;for(int i=0;i<g;i++)if(l.t(i)){no++;B O=orbit(G,i);for(int j=0;j<4;j++)l.w[j]&=~O.w[j];}if(no*ratio_>cc){fast(c,need,rem);return;}}
 nodes++;symn++; if(el()>tlim)timeout_=stop=true; if(nodes>cap)stop=true; if(stop)return;
 int x=pick(c,need);if(x<0)return; if(force>=0)x=force;
 for(;;){ if(cnt4(c,cm[x])<need[x])return; vector<int>cs;for(int i=0;i<g;i++)if(c.t(i)&&cm[x].t(i))cs.push_back(i); if(cs.empty())return;
  int z=mode==1?cs[rng()%cs.size()]:cs[0]; auto S=stabpt(G,z); B o;Sv v=push(z,c,o);need[x]--;
  int f=(np==1&&need[x]>0)?x:-1; if(f>=0){ban=B();banx=x;}
  sym(o,need,rem-1,S,f); if(f>=0)banx=-1; need[x]++;pop(v);if(stop)return;
  B O=orbit(G,z);for(int j=0;j<4;j++)c.w[j]&=~O.w[j];
  if(force>=0)for(int i=0;i<g;i++)if(O.t(i)){if(cls[i]!=x)abort();int d=sub_[i][P[0]];ban.s(d);ban.s(sub_[P[0]][i]);c.r(sub_[P[0]][i]==0?i:add_[P[0]][sub_[P[0]][i]]);}
 }}
int main(int a,char**v){t0=clock();auto rd=[](string s){vector<int>r;stringstream t(s);string y;while(getline(t,y,','))r.push_back(stoi(y));return r;};
 n=rd(v[1]);q=rd(v[2]);N=atoi(v[3]);string M=v[4];mode=M=="find"?1:M=="count"?2:M=="closure"?3:0;int sh=a>5?atoi(v[5]):0,nsH=a>6?atoi(v[6]):1;if(a>7)tlim=atof(v[7]);if(mode==1)rng.seed(sh+77);
 int R=n.size();g=k=1;for(int x:n)g*=x;for(int x:q)k*=x; if(g>256||k>16||(int)q.size()!=R)return 2; int H=g/k;
 auto dec=[&](int x,vector<int>&m){vector<int>r(R);for(int i=0;i<R;i++){r[i]=x%m[i];x/=m[i];}return r;};
 auto enc=[&](const vector<int>&r,vector<int>&m){int x=0;for(int i=R-1;i>=0;i--)x=x*m[i]+((r[i]%m[i])+m[i])%m[i];return x;};
 for(int i=0;i<g;i++){auto x=dec(i,n);cls[i]=enc(x,q);cm[cls[i]].s(i);for(int j=0;j<g;j++){auto y=dec(j,n),s=x,d=x;for(int l=0;l<R;l++)s[l]+=y[l],d[l]-=y[l];add_[i][j]=enc(s,n);sub_[i][j]=enc(d,n);}}
 for(int i=0;i<g;i++)half_[add_[i][i]].s(i);
 for(int i=0;i<g;i++)for(int j=0;j<g;j++)kadd[cls[i]][cls[j]]=cls[add_[i][j]];
 vector<int>capc(k,H);capc[0]--;int t=0;for(int i=1;i<g;i++)if(add_[i][i]==0){t++;capc[cls[i]]++;}
 mktrans(); for(int i=1;i<g;i++)if(add_[i][i]==0)capB2.s(i); if(getenv("DEAD"))useDead=1; if(getenv("SYMC"))symc=atoi(getenv("SYMC")); if(getenv("RATIO"))ratio_=atof(getenv("RATIO")); if(getenv("SYMD"))symd=atoi(getenv("SYMD")); if(getenv("DEADMAX"))deadmax=atoi(getenv("DEADMAX")); if(getenv("DEADREM"))deadrem=atoi(getenv("DEADREM"));
 // affine generators preserving H
 vector<Pm>G; auto tryaut=[&](vector<vector<int>>im){Pm p{};for(int i=0;i<g;i++){auto x=dec(i,n);vector<int>r(R,0);for(int l=0;l<R;l++)for(int m=0;m<R;m++)r[m]+=x[l]*im[l][m];p[i]=enc(r,n);}
  for(int i=0;i<g;i++)for(int j=0;j<g;j++)if(p[add_[i][j]]!=add_[p[i]][p[j]])return; if(true){vector<int>s(g);for(int i=0;i<g;i++)s[p[i]]++;for(int e:s)if(e!=1)return;}
  for(int i=0;i<g;i++)if(cls[i]==0&&cls[p[i]]!=0)return; addgen(G,p);};
 vector<vector<int>>I(R,vector<int>(R,0));for(int i=0;i<R;i++)I[i][i]=1;
 for(int i=0;i<R;i++){for(int u:{3,-1,5}){auto m=I;m[i][i]=u;tryaut(m);}for(int j=0;j<R;j++)if(i!=j){auto m=I;for(int c=1;c<n[j];c*=2){m[i][j]=c;tryaut(m);}m=I;swap(m[i],m[j]);tryaut(m);}}
 int naut=G.size();
 for(int i=0;i<R;i++){vector<int>e(R,0);e[i]=1;int z=enc(e,n);Pm p{};for(int j=0;j<g;j++)p[j]=add_[j][z];G.push_back(p);}
 // class vectors
 vector<u64>V;vector<int>m(k,0);long long raw=0;
 vector<int>cor(k,0);
 function<void(int,int)>en=[&](int x,int left){ if(x==k){if(left)return;raw++;u64 e=0;for(int i=0;i<k;i++)e|=(u64)m[i]<<(4*i);V.push_back(e);return;}
  if(raw>60000000)return; int lo=x==k-1?left:0;
  for(int val=lo;val<=min(left,15);val++){ m[x]=val; bool ok=true;
   for(int c=0;c<k&&ok;c++){int s=0;for(int y=0;y<=x;y++){int w=kadd[y][c];if(w<=x)s+=m[y]*(c?m[w]:m[y]-1);} if(s>capc[c])ok=false;}
   // capacity 0: later classes hold at least the even spread
   if(ok)en(x+1,left-val); m[x]=0; if(!ok&&val>=2)break; }};
 en(0,N); if(raw>60000000){printf("too many vectors\n");return 3;} sort(V.begin(),V.end());
 vector<array<u8,16>>kp;for(auto&p:G){array<u8,16>r{};for(int i=0;i<g;i++)r[cls[i]]=cls[p[i]];kp.push_back(r);}
 auto act=[&](u64 e,int i){u64 r=0;for(int x=0;x<k;x++)r|=(e>>(4*x)&15)<<(4*kp[i][x]);return r;};
 vector<u64>rep;vector<u64>osz; if(mode==2)rep=V; else{vector<bool>seen(V.size());vector<u64>st;for(size_t i=0;i<V.size();i++)if(!seen[i]){rep.push_back(V[i]);seen[i]=1;st={V[i]};u64 c=0;while(!st.empty()){u64 e=st.back();st.pop_back();c++;for(size_t h=0;h<G.size();h++){u64 f=act(e,h);size_t j=lower_bound(V.begin(),V.end(),f)-V.begin();if(j>=V.size()||V[j]!=f)abort();if(!seen[j]){seen[j]=1;st.push_back(f);}}}osz.push_back(c);}}
 printf("# G=%s K=%s N=%d mode=%s order=%d t=%d count=%d/%d autgens=%d vectors=%lld orbits=%zu shard=%d/%d prep=%.1fs\n",v[1],v[2],N,v[4],g,t,N*(N-1),g-1+t,naut,raw,rep.size(),sh,nsH,el());fflush(stdout);
 if(M=="vec"){for(size_t i=0;i<rep.size();i++){for(int x=0;x<k;x++)printf("%d ",(int)(rep[i]>>(4*x)&15));printf(" x%lu\n",osz[i]);}return 0;}
 auto run=[&](u64 e){int need[16]={0};for(int x=0;x<k;x++)need[x]=e>>(4*x)&15; np=0;PB=SB=DB=B();for(int d=0;d<k;d++){tot[d]=0;for(int y=0;y<k;y++)tot[d]+=need[y]*(d?need[kadd[y][d]]:need[y]-1);} banx=-1; B c;for(int i=0;i<g;i++)c.s(i);
  if(mode==2){fast(c,need,N);return;}
  // stabiliser of the vector, random Schreier elements
  unordered_map<u64,pair<u64,int>>par;vector<u64>o{e};par[e]={e,-1};
  vector<Pm>S; {for(size_t i=0;i<o.size();i++)for(size_t h=0;h<G.size();h++){u64 f=act(o[i],h);if(!par.count(f)){par[f]={o[i],(int)h};o.push_back(f);}}
   static vector<Pm>iv;if(iv.empty())for(auto&p:G)iv.push_back(inv(p)); Rnd R(G);
   for(int i=0;i<30;i++){Pm p=R.next();u64 f=0;for(int x=0;x<g;x++)f=f&~(15ull<<(4*cls[p[x]]))|((e>>(4*cls[x])&15)<<(4*cls[p[x]]));
    while(f!=e){auto pr=par.at(f);p=mul(p,iv[pr.second]);f=pr.first;} for(int x=0;x<g;x++)if((e>>(4*cls[x])&15)!=(e>>(4*cls[p[x]])&15))abort(); addgen(S,p);}
   for(int h=0;h<g;h++)if(cls[h]==0&&h&&(h&(h-1))==0){Pm p{};for(int j=0;j<g;j++)p[j]=add_[j][h];addgen(S,p);} }
  sym(c,need,N,S,-1);};
 if(mode==1){if(!rep.empty())for(u64 it=0;!stop||sols.empty();it++){if(el()>tlim)break;stop=false;cap=nodes+20000;run(rep[rng()%rep.size()]);}}
 else for(size_t i=getenv("START")?atoi(getenv("START")):sh;i<rep.size();i+=nsH){u64 b=nodes;double tb=el();run(rep[i]);if(mode==0&&el()-tb>5){printf("  v%zu ",i);for(int x=0;x<k;x++)printf("%d",(int)(rep[i]>>(4*x)&15));printf(" nodes=%lu %.1fs\n",nodes-b,el()-tb);fflush(stdout);}if(stop)break;}
 if(mode==3){set<u64>C;vector<u64>st;auto ins=[&](u64 e){if(C.insert(e).second)st.push_back(e);};for(auto&s:sols){u64 e=0;for(int x:s)e|=1ull<<x;ins(e);}while(!st.empty()){u64 e=st.back();st.pop_back();for(auto&p:G){u64 f=0;for(int x=0;x<g;x++)if(e>>x&1)f|=1ull<<p[x];ins(f);}}cnt=C.size();}
 const char*res=timeout_?"TIMEOUT":!sols.empty()?"FOUND":mode==1?"notfound":cnt?"COUNTED":"NONE";
if(getenv("START"))printf("RESUMED from vector %s\n",getenv("START"));
 printf("RESULT G=%s K=%s N=%d mode=%s shard=%d/%d %s count=%lu nodes=%lu symnodes=%lu time=%.1fs",v[1],v[2],N,v[4],sh,nsH,res,cnt,nodes,symn,el());
 if(!sols.empty()&&mode<2){printf(" set=");for(int x:sols[0]){auto r=dec(x,n);printf("(");for(int i=0;i<R;i++)printf(i?",%d":"%d",r[i]);printf(")");}}puts("");}
