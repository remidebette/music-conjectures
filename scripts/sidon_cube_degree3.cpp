// Images of a cube F_2^a in (Z/8)^k under a map of degree at most 3:
// phi(x) = sum_i x_i a_i + 2 sum_{i<j} x_i x_j b_ij + 4 sum_{i<j<l} x_i x_j x_l c_ijl  (x_i in {0,1}).
// Annealing on the coefficients; cost = number of coincidences among the sums of two (Babai-Sos notion).
// Usage: cube3 K A SEED ITERS
#include <bits/stdc++.h>
using namespace std;
int K,A,N;unsigned M3,MLOW;
static inline unsigned add(unsigned x,unsigned y){return ((x&MLOW)+(y&MLOW))^((x^y)&~MLOW&M3);}
static inline unsigned dbl(unsigned x){return add(x,x);}
vector<unsigned> a,b,c,phi;vector<int> cnt;vector<char> isd;
long eval(){
 phi[0]=0;
 for(int x=1;x<N;x++){int i=31-__builtin_clz(x);int r=x^(1<<i);unsigned v=add(phi[r],a[i]);
  for(int j=0;j<i;j++)if(r>>j&1){v=add(v,b[i*A+j]);for(int l=0;l<j;l++)if(r>>l&1)v=add(v,c[(i*A+j)*A+l]);}
  phi[x]=v;}
 fill(cnt.begin(),cnt.end(),0);fill(isd.begin(),isd.end(),0);
 long cost=0;
 for(int x=0;x<N;x++)isd[dbl(phi[x])]=1;
 for(int x=0;x<N;x++)for(int y=x+1;y<N;y++){unsigned s=add(phi[x],phi[y]);cost+=cnt[s]+isd[s];cnt[s]++;}
 return cost;}
int main(int argc,char**argv){K=atoi(argv[1]);A=atoi(argv[2]);unsigned seed=atoi(argv[3]);long iters=atol(argv[4]);
 N=1<<A;M3=(1u<<(3*K))-1;MLOW=0;for(int i=0;i<K;i++)MLOW|=3u<<(3*i);
 unsigned M2=0,M4=0;for(int i=0;i<K;i++){M2|=6u<<(3*i);M4|=4u<<(3*i);}
 mt19937 rng(seed);a.assign(A,0);b.assign(A*A,0);c.assign(A*A*A,0);phi.resize(N);cnt.resize(1<<(3*K));isd.resize(1<<(3*K));
 for(auto&v:a)v=rng()&M3;for(auto&v:b)v=rng()&M2;for(auto&v:c)v=rng()&M4;
 long cur=eval(),best=cur;
 for(long it=0;it<iters&&cur>0;it++){
  double T=0.6*(1.0-(double)it/iters)+0.08;
  int t=rng()%3;unsigned*p;unsigned old;
  if(t==0){p=&a[rng()%A];old=*p;*p=rng()&M3;}
  else if(t==1){int i=1+rng()%(A-1),j=rng()%i;p=&b[i*A+j];old=*p;*p=rng()&M2;}
  else{int i=2+rng()%(A-2),j=1+rng()%(i-1+ (i==1)),l=rng()%j;if(j>=i){continue;}p=&c[(i*A+j)*A+l];old=*p;*p=rng()&M4;}
  long cst=eval();
  if(cst<=cur||exp((cur-cst)/T)*4294967296.0>rng()){cur=cst;if(cst<best)best=cst;}else *p=old;
 }
 printf("K=%d A=%d size=%d seed=%u best clashes=%ld\n",K,A,N,seed,best);
 if(cur==0){eval();for(int x=0;x<N;x++)printf("%o ",phi[x]);printf("\n");}
}
