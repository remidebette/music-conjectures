// Quadratic sections of W2(F_q) x F_q x F_q (q = 2^a) that are Sidon sets in the sense of Babai and
// Sos, among those invariant under a symmetry of odd order R. The group is (Z/4)^a x (Z/2)^(2a); a
// section is the set of the q^2 = sqrt(n) points (x, g(z), y, h(z)), z = (x, y) in F_q^2 (see
// scripts/sidon_witt_sections.py). The symmetry, with s of order R in F_q:
//     (x, y) -> (s x, s^k y),   g -> s^2 g,   h -> s^m h.
// Used for the note notes/problems/green31-sidon-open-region.md. Search, not proof.
//
// Build:  g++ -O3 -march=native -fopenmp -o out/sidon_sections_kernel scripts/sidon_sections_kernel.cpp
// Use:    out/sidon_sections_kernel a R k m [count] [nofilter] [spaces]
//           searches all pairs (g, h); prints FOUND lines and a RESULT line. R = 1 means no symmetry.
//           count: only count the g left by steps 1 and 2; nofilter: leave out step 1 (a check);
//           spaces: step 3 also where step 3' applies (a check).
//           An x^(2^i + 2^j) prints as [t0,i,j], y^(2^i + 2^j) as [t1,i,j], x^(2^i) y^(2^j) as [t2,i,j],
//           coefficients as integers whose bits are the coordinates in F_2[X] modulo POLY[a].
//           2 1 0 0: 9216 pairs, all the Sidon sections for q = 4.
//           4 5 k 0 (k = 0..4) and 4 3 k 0 (k = 1, 2): none for q = 16, in seconds.
//         out/sidon_sections_kernel plant n size
//           checks the search of step 3 on random sets S that have a solution by construction.
//         OMP_NUM_THREADS sets the number of threads.
//
// Method. Let B_g, B_h be the polarisations and C(z1, z2) = (x1 x2 + B_g(z1, z2), B_h(z1, z2)). The
// section is a Sidon set exactly when C(z1, z2) != 0 for all nonzero distinct z1, z2. C(z1, .) is
// F_2-linear on F_2^(2a) and C(z1, z1) = (x1^2, 0), so C(z1, .) must be bijective for x1 != 0 and have
// kernel {0, z1} for x1 = 0.
//  1. Filter on g alone: the first component of C(z1, .) has rank a for x1 != 0, at least a - 1 for
//     x1 = 0.
//  2. g is taken up to x -> s x, the Frobenius map, and the additive substitutions y -> A(y) + B(x)
//     that commute with the symmetry.
//  3. S is the set of the values of the polarised h-monomials at the pairs where the first component
//     of C is 0, written in F_2^n, with n the dimension of the F_2-span of all values. An h is an
//     F_2-linear map L from F_2^n to F_2^a, and works exactly when its kernel misses S. (For m = 0
//     every L comes from an invariant h; for m != 0 the maps L are more than the invariant h, so
//     "none" is still conclusive, and the count of pairs is too large.) Such an L is, up to a linear
//     bijection of F_2^a, a space W of dimension a of linear forms on F_2^n with no s in S where all
//     of them are 0. At most 2^(d-1) - 1 of the 2^d - 1 nonzero forms of W (d = dim W) are 0 at a
//     given s, so some form f in W is 0 on at most the fraction (2^(d-1) - 1) / (2^d - 1) of S. The
//     search tries each such f (Walsh transform), and goes on with the part of S where f is 0 and
//     with d - 1.
//  3'. For m != 0 and few h (q^(number of h-monomials) <= 2^26), every invariant h is tried instead,
//     up to a scalar.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <set>
#include <array>
#include <algorithm>
#include <omp.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
int a,q; int POLY[]={0,3,7,11,19,37,67}; int T[64][64],F[64][6];
int mulq(int u,int v){int r=0;while(v){if(v&1)r^=u;u<<=1;if(u&q)u^=POLY[a];v>>=1;}return r;}
struct Mon{int t,i,j;}; vector<Mon> M;
int pv(const Mon&m,int x1,int y1,int x2,int y2){
  if(m.t==0)return T[F[x1][m.i]][F[x2][m.j]]^T[F[x1][m.j]][F[x2][m.i]];
  if(m.t==1)return T[F[y1][m.i]][F[y2][m.j]]^T[F[y1][m.j]][F[y2][m.i]];
  return T[F[x1][m.i]][F[y2][m.j]]^T[F[x2][m.i]][F[y1][m.j]];}
int idx[3][6][6];
typedef set<vector<u32>> Sols;
template<class I> static void walsh(vector<I>&w,int n){int N=1<<n;for(int h=1;h<N;h*=2)for(int i=0;i<N;i+=2*h){I*p=&w[i],*r=&w[i+h];
  if(h>=16){
#pragma GCC ivdep
    for(int j=0;j<h;j++){I A=p[j],B=r[j];p[j]=A+B;r[j]=A-B;}}
  else for(int j=0;j<h;j++){I A=p[j],B=r[j];p[j]=A+B;r[j]=A-B;}}}
// S: distinct nonzero vectors in the coordinates listed in bits (positions in the original F_2^n)
// I: counters of the transform, 16 bits when S is small enough
template<class I> static void rec(const vector<u32>&S,vector<int>&bits,int d,vector<u32>&W,Sols&out,u64&nodes){
  int n=bits.size();nodes++;
  auto lift=[&](u32 f){u32 g=0;for(int i=0;i<n;i++)if(f>>i&1)g|=1u<<bits[i];return g;};
  auto emit=[&](){vector<u32> B=W;int r=0;for(int b=31;b>=0;b--){int p=-1;for(size_t i=r;i<B.size();i++)if(B[i]>>b&1){p=i;break;}if(p<0)continue;swap(B[p],B[r]);for(size_t i=0;i<B.size();i++)if((int)i!=r&&(B[i]>>b&1))B[i]^=B[r];r++;}sort(B.begin(),B.end());out.insert(B);};
  if(d==1){ // all f with f.s = 1 for every s in S
    u32 piv[32]={0};int rhs[32]={0};
    for(u32 s:S){int c=1;u32 v=s;for(int b=n-1;b>=0&&v;b--)if(v>>b&1){if(piv[b]){v^=piv[b];c^=rhs[b];}else{piv[b]=v;rhs[b]=c;v=0;c=0;}}if(v==0&&c)return;}
    vector<int> fr;for(int b=0;b<n;b++)if(!piv[b])fr.push_back(b);
    for(u32 e=0;e<(1u<<fr.size());e++){u32 f=0;for(size_t i=0;i<fr.size();i++)if(e>>i&1)f|=1u<<fr[i];
      for(int b=0;b<n;b++)if(piv[b]){int c=rhs[b]^(__builtin_popcount(f&piv[b]&((1u<<b)-1))&1);if(c)f|=1u<<b;}
      if(!f)continue;
      W.push_back(lift(f));emit();W.pop_back();}
    return;}
  vector<I> w(1<<n,0);for(u32 s:S)w[s]++;walsh(w,n);int m=S.size();
  long lim=(long)m*((1<<(d-1))-1);int den=(1<<d)-1; // kills K=(m+w)/2, need K*den<=lim
  for(u32 f=1;f<(1u<<n);f++){long K=(m+w[f])/2;if(K*den>lim)continue;
    int p=31-__builtin_clz(f);vector<int> b2=bits;b2.erase(b2.begin()+p);vector<u32> S2;u32 lo=(1u<<p)-1;
    for(u32 s:S)if(!(__builtin_popcount(s&f)&1))S2.push_back((s&lo)|((s>>(p+1))<<p));
    W.push_back(lift(f));rec<I>(S2,b2,d-1,W,out,nodes);W.pop_back();}}
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);
  if(c<4||(c<5&&strcmp(v[1],"plant"))){fprintf(stderr,"use: sidon_sections_kernel a R k m [count] [nofilter] [spaces]  |  plant n size\n");return 2;}
  if(!strcmp(v[1],"plant")){int n=atoi(v[2]),sz=atoi(v[3]);for(int tr=0;tr<3;tr++){srand(tr+1);u32 f[4];for(auto&x:f)x=1+rand()%((1<<n)-1);set<u32>s;while((int)s.size()<sz){u32 x=rand()&((1<<n)-1);bool k=true;for(u32 g:f)if(__builtin_popcount(g&x)&1)k=false;if(!k)s.insert(x);}
      vector<u32>S(s.begin(),s.end());vector<int>b;for(int i=0;i<n;i++)b.push_back(i);vector<u32>W;Sols o;u64 nd=0;double t=omp_get_wtime();rec<int16_t>(S,b,4,W,o,nd);printf("planted n=%d |S|=%d: found %zu, nodes %lu, %.1fs\n",n,sz,o.size(),nd,omp_get_wtime()-t);}return 0;}
  a=atoi(v[1]);int R=atoi(v[2]),k=atoi(v[3]),m=atoi(v[4]);bool listonly=false,nofilter=false,spaces=false;for(int i=5;i<c;i++){if(!strcmp(v[i],"count"))listonly=true;else if(!strcmp(v[i],"spaces"))spaces=true;else if(!strcmp(v[i],"nofilter"))nofilter=true;else{fprintf(stderr,"unknown option %s\n",v[i]);return 2;}}
  if(a<1||a>6||R<1){fprintf(stderr,"need 1 <= a <= 6 and R >= 1\n");return 2;}q=1<<a;
  for(int u=0;u<q;u++){for(int w=0;w<q;w++)T[u][w]=mulq(u,w);F[u][0]=u;for(int i=1;i<6;i++)F[u][i]=mulq(F[u][i-1],F[u][i-1]);}
  for(int t=0;t<2;t++)for(int i=0;i<a;i++)for(int j=i+1;j<a;j++){idx[t][i][j]=idx[t][j][i]=M.size();M.push_back({t,i,j});}
  for(int i=0;i<a;i++)for(int j=0;j<a;j++){idx[2][i][j]=M.size();M.push_back({2,i,j});}
  vector<int> gl,hl;vector<int> pos(M.size(),-1);
  for(size_t t=0;t<M.size();t++){int e1=1<<M[t].i,e2=1<<M[t].j;int w=(M[t].t==0?e1+e2:M[t].t==1?k*(e1+e2):e1+k*e2)%R;if(w==2%R){pos[t]=gl.size();gl.push_back(t);}if(w==m%R)hl.push_back(t);}
  int ng=gl.size(),nh=hl.size();u64 tg=1;for(int i=0;i<ng;i++)tg*=q;int N=q*q;
  printf("a=%d R=%d k=%d m=%d ng=%d nh=%d, g vectors %lu\n",a,R,k,m,ng,nh,tg);
  // a >= 2: g = 0 fails step 1, and h = 0 leaves C(z1, .) of rank at most a
  if(a>1&&(!nh||!ng)){printf("RESULT a=%d R=%d k=%d m=%d: no monomial for %s, pairs (g, h) 0\n",a,R,k,m,ng?"h":"g");return 0;}
  if(!nh||!ng||nh*a>64||tg>(1ull<<32)){printf("NOT RUN: out of range\n");return 1;}
  // (1) filter
  vector<int> zs;for(int z=1;z<N;z++)zs.push_back(z);srand(1);for(int i=zs.size()-1;i>0;i--)swap(zs[i],zs[rand()%(i+1)]);
  vector<array<array<unsigned char,12>,24>> tab(N);for(int z:zs)for(int b=0;b<2*a;b++){int z2=1<<b;tab[z][23][b]=T[z%q][z2%q];for(int i=0;i<ng;i++)tab[z][i][b]=pv(M[gl[i]],z%q,z/q,z2%q,z2/q);}
  vector<unsigned char> ok(tg,0);
  #pragma omp parallel for schedule(dynamic,4096)
  for(u64 cg=0;cg<tg;cg++){int g[24];u64 u=cg;for(int i=0;i<ng;i++){g[i]=u%q;u/=q;}bool good=true;
    for(int z:zs){int piv[6]={0},r=0;for(int b=0;b<2*a&&r<a;b++){int x=tab[z][23][b];for(int i=0;i<ng;i++)x^=T[g[i]][tab[z][i][b]];for(int e=a-1;e>=0&&x;e--)if(x>>e&1){if(piv[e])x^=piv[e];else{piv[e]=x;r++;x=0;}}}
      if(r<(z%q?a:a-1)){good=false;break;}}
    ok[cg]=nofilter||good;}
  u64 pass=0;for(auto x:ok)pass+=x;printf(nofilter?"all g kept, no filter: %lu\n":"g passing the rank filter: %lu\n",pass);
  // (2) orbits
  vector<vector<vector<pair<int,int>>>> gens; // gens[s][i] = list (target monomial position, coefficient) for monomial i ; frobenius separately
  int th=2;{ // primitive element
    for(int e=2;e<q;e++){int x=e,o=1;while(x!=1){x=T[x][e];o++;}if(o==q-1){th=e;break;}}if(q==2)th=1;}
  auto pw=[&](int u,int e){int r=1;while(e--)r=T[r][u];return r;};auto inv=[&](int u){return pw(u,q-2);};
  auto addgen=[&](int s,vector<array<int,3>> sub){ // x->s x ; y -> sum over (var,t,coef) coef*var^(2^t)
    vector<vector<pair<int,int>>> G(ng);int is2=inv(T[s][s]);
    for(int i=0;i<ng;i++){Mon mo=M[gl[i]];vector<int> co(M.size(),0);
      auto term=[&](int v1,int e1,int v2,int e2,int cf){e1%=a;e2%=a;if(v1==v2){if(e1==e2)return;co[idx[v1][e1][e2]]^=cf;}else if(v1==0)co[idx[2][e1][e2]]^=cf;else co[idx[2][e2][e1]]^=cf;};
      auto ex=[&](int var,int e){vector<array<int,3>> L;if(var==0)L.push_back({0,e,F[s][e]});else for(auto&b:sub)L.push_back({b[0],b[1]+e,F[b[2]][e]});return L;};
      auto A=ex(mo.t==1,mo.i),B=ex(mo.t!=0,mo.j);for(auto&p:A)for(auto&r:B)term(p[0],p[1],r[0],r[1],T[p[2]][r[2]]);
      for(size_t t=0;t<M.size();t++)if(co[t]){if(pos[t]<0){printf("generator leaves the weight space\n");exit(1);}G[i].push_back({pos[t],T[co[t]][is2]});}}
    gens.push_back(G);};
  addgen(th,{{1,0,1}});addgen(1,{{1,0,th}});
  for(int t=0;t<a;t++){ if(t&&(k*(1<<t)-k)%R==0)for(int mu=1;mu<q;mu++){bool inj=true;for(int y=1;y<q;y++)if((y^T[mu][F[y][t]])==0)inj=false;if(inj)addgen(1,{{1,0,1},{1,t,mu}});}
    if(((1<<t)-k)%R==0)for(int b=0;b<a;b++)addgen(1,{{1,0,1},{0,t,1<<b}});}
  vector<pair<u64,u64>> reps;u64 tot=0;
  for(u64 cg=0;cg<tg;cg++)if(ok[cg]==1){vector<u64> st{cg};ok[cg]=2;u64 sz=0;while(!st.empty()){u64 x=st.back();st.pop_back();sz++;int g[24];u64 u=x;for(int i=0;i<ng;i++){g[i]=u%q;u/=q;}
      auto push=[&](int*h){u64 y=0;for(int i=ng-1;i>=0;i--)y=y*q+h[i];if(ok[y]==0){printf("filter not invariant\n");exit(1);}if(ok[y]==1){ok[y]=2;st.push_back(y);}};
      int h[24];for(int i=0;i<ng;i++)h[i]=F[g[i]][1];push(h);
      for(auto&G:gens){memset(h,0,sizeof h);for(int i=0;i<ng;i++)if(g[i])for(auto&p:G[i])h[p.first]^=T[g[i]][p.second];push(h);}}
    reps.push_back({cg,sz});tot+=sz;}
  printf("orbits: %zu (total %lu)\n",reps.size(),tot);
  // (3) coordinates for h values
  vector<int> p1,p2;vector<u64> hv;for(int z1=1;z1<N;z1++)for(int z2=z1+1;z2<N;z2++){p1.push_back(z1);p2.push_back(z2);u64 x=0;for(int i=0;i<nh;i++)x|=(u64)pv(M[hl[i]],z1%q,z1/q,z2%q,z2/q)<<(a*i);hv.push_back(x);}
  vector<u64> B;vector<int> top;for(u64 x:hv){for(size_t i=0;i<B.size();i++)if(x>>top[i]&1)x^=B[i];if(x){int t=63-__builtin_clzll(x);for(auto&b:B)if(b>>t&1)b^=x;B.push_back(x);top.push_back(t);}}
  int n=B.size();vector<u32> cv;for(u64 x:hv){u32 r=0;for(int i=0;i<n;i++)if(x>>top[i]&1)r|=1u<<i;cv.push_back(r);}
  printf("n = dim of the h-value space = %d\n",n);if(listonly)return 0;
  if(n>24){printf("NOT RUN: n > 24\n");return 1;}
  if(m%R&&nh*a<=26&&!spaces){ // (3') m != 0: every invariant h up to a scalar, against the values at the pairs with C1 = 0
    vector<u32> P;for(u32 h=1;h<(1u<<(nh*a));h++){int lead=0;for(u32 u=h;u;u>>=a)if(u&(q-1)){lead=u&(q-1);break;}if(lead==1)P.push_back(h);}
    u64 pairs=0;double t0=omp_get_wtime();
    for(auto&rp:reps){int g[24];u64 u=rp.first;for(int i=0;i<ng;i++){g[i]=u%q;u/=q;}
      vector<u64> S;for(size_t p=0;p<p1.size();p++){int x=T[p1[p]%q][p2[p]%q];for(int i=0;i<ng;i++)if(g[i])x^=T[g[i]][pv(M[gl[i]],p1[p]%q,p1[p]/q,p2[p]%q,p2[p]/q)];if(!x)S.push_back(hv[p]);}
      sort(S.begin(),S.end());S.erase(unique(S.begin(),S.end()),S.end());u64 good=0;
      #pragma omp parallel for reduction(+:good) schedule(dynamic,1024)
      for(size_t e=0;e<P.size();e++){bool hit=false;for(size_t j=0;j<S.size()&&!hit;j++){int x=0;for(int i=0;i<nh;i++)x^=T[P[e]>>(a*i)&(q-1)][S[j]>>(a*i)&(q-1)];hit=x==0;}
        if(!hit){good++;
          #pragma omp critical
          if(pairs+good<=3){printf("FOUND g:");for(int i=0;i<ng;i++)if(g[i])printf(" %d*[t%d,%d,%d]",g[i],M[gl[i]].t,M[gl[i]].i,M[gl[i]].j);printf(" h:");for(int i=0;i<nh;i++)if(P[e]>>(a*i)&(q-1))printf(" %d*[t%d,%d,%d]",P[e]>>(a*i)&(q-1),M[hl[i]].t,M[hl[i]].i,M[hl[i]].j);printf("\n");}}}
      pairs+=good*(q-1)*rp.second;}
    printf("RESULT a=%d R=%d k=%d m=%d: orbits of g %zu, h up to a scalar %zu, pairs (g, h) %lu, %.1fs\n",a,R,k,m,reps.size(),P.size(),pairs,omp_get_wtime()-t0);return 0;}
  u64 found=0,done=0,weighted=0,zero=0,nodes=0;double t0=omp_get_wtime();size_t smin=SIZE_MAX,smax=0;
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t r=0;r<reps.size();r++){int g[24];u64 u=reps[r].first;for(int i=0;i<ng;i++){g[i]=u%q;u/=q;}
    vector<u32> S;for(size_t p=0;p<p1.size();p++){int x=T[p1[p]%q][p2[p]%q];for(int i=0;i<ng;i++)if(g[i])x^=T[g[i]][pv(M[gl[i]],p1[p]%q,p1[p]/q,p2[p]%q,p2[p]/q)];if(!x)S.push_back(cv[p]);}
    sort(S.begin(),S.end());S.erase(unique(S.begin(),S.end()),S.end());Sols o;u64 nd=0;bool z=!S.empty()&&S[0]==0;
    if(!z){vector<int> b;for(int i=0;i<n;i++)b.push_back(i);vector<u32> W;if(S.size()<=INT16_MAX)rec<int16_t>(S,b,a,W,o,nd);else rec<int32_t>(S,b,a,W,o,nd);}
    #pragma omp critical
    {done++;zero+=z;nodes+=nd;if(!z){smin=min(smin,S.size());smax=max(smax,S.size());}if(o.size()){found+=o.size();weighted+=o.size()*reps[r].second;if(found<=o.size()*3){printf("FOUND g code %lu (orbit %lu): %zu spaces W; g:",reps[r].first,reps[r].second,o.size());for(int i=0;i<ng;i++)if(g[i])printf(" %d*[t%d,%d,%d]",g[i],M[gl[i]].t,M[gl[i]].i,M[gl[i]].j);printf(" W:");for(u32 x:*o.begin())printf(" %x",x);printf("\n");}}
     if(done%100==0||done<=16){printf("  %lu/%zu orbits, %.0fs, nodes %lu\n",done,reps.size(),omp_get_wtime()-t0,nodes);}}}
  u64 gla=1;for(int i=0;i<a;i++)gla*=(1<<a)-(1<<i);
  printf("RESULT a=%d R=%d k=%d m=%d: orbits of g %zu, excluded at once (0 in S) %lu, ",a,R,k,m,reps.size(),zero);
  if(smin<=smax)printf("|S| %zu..%zu, ",smin,smax);
  printf("spaces W found %lu, pairs (g, h) %lu, %.1fs\n",found,weighted*gla,omp_get_wtime()-t0);}
