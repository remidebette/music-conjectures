// Sidon sets in the sense of Babai and Sos in the group (Z/q)^k: a + b = c + d inside the set
// only for the same pair, or for two doubles a = b, c = d. Used for the note
// notes/problems/green31-sidon-open-region.md. Search, not proof.
//
// Build:  cc -O2 -o out/sidon_search scripts/sidon_search.c -lm
// Use:    out/sidon_search local q k t seconds seed
//           local search (annealing on remove-one, add-one moves) for a Sidon set of t elements;
//           prints FOUND and the set (elements as integers in base q, digit i is coordinate i),
//           or FAIL and the least number of bad pairs of sums it reached.
//         out/sidon_search exact q k t     (q odd)
//           depth-first search, with 0 in the set by translation: for q odd the set is Sidon
//           exactly when its differences are distinct. Prints a set of t elements, or NONE.
//         out/sidon_search exact q k t 1   (q prime)
//           the same with the element 1 also in the set: the linear maps of (Z/q)^k move any
//           nonzero element to 1. (Z/5)^3 with t = 10: NONE in about a minute.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
static int q,k,n;
static inline int add(int a,int b){int r=0,m=1;for(int i=0;i<k;i++){int x=(a%q+b%q)%q;r+=x*m;m*=q;a/=q;b/=q;}return r;}
static int *cnt,*dbl,*S,t,*inS;
static unsigned long long rs=88172645463325252ULL;
static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static long cost;
// cost contribution change when adding pair-sum s (non-double): new violations = cnt[s] + dbl[s]
// adding double at s: new violations = cnt[s]
static long delta_remove(int x){ // removing x from S (x in S)
  long d=0;
  // pairs (x,y), y in S, y!=x: decrement cnt[x+y]; double 2x: decrement dbl
  // compute sequentially (sums x+y for distinct y are distinct since y distinct)
  for(int i=0;i<t;i++){int y=S[i]; if(y==x) continue; int s=add(x,y); d-= (cnt[s]-1)+dbl[s]; cnt[s]--;}
  int s2=add(x,x); d-=cnt[s2]; dbl[s2]--;
  // restore
  for(int i=0;i<t;i++){int y=S[i]; if(y==x) continue; cnt[add(x,y)]++;}
  dbl[s2]++;
  return d;
}
static void do_remove(int idx){int x=S[idx];
  for(int i=0;i<t;i++){int y=S[i]; if(i==idx) continue; int s=add(x,y); cost-=(cnt[s]-1)+dbl[s]; cnt[s]--;}
  int s2=add(x,x); dbl[s2]--; cost-=cnt[s2];
  inS[x]=0; S[idx]=S[t-1]; t--; }
static long delta_add(int x){ // x not in S
  long d=0; int s2=add(x,x);
  // add pairs then double; pairs x+y distinct sums
  for(int i=0;i<t;i++){int s=add(x,S[i]); d+=cnt[s]+dbl[s]; cnt[s]++;}
  d+=cnt[s2]; // double vs pair sums (including new ones)
  for(int i=0;i<t;i++) cnt[add(x,S[i])]--;
  return d;}
static void do_add(int x){int s2=add(x,x);
  for(int i=0;i<t;i++){int s=add(x,S[i]); cost+=cnt[s]+dbl[s]; cnt[s]++;}
  cost+=cnt[s2]; dbl[s2]++; S[t++]=x; inS[x]=1;}
static long full_cost(){long c=0; for(int s=0;s<n;s++) c+= (long)cnt[s]*(cnt[s]-1)/2 + (long)cnt[s]*dbl[s]; return c;}
static int local_main(int argc,char**argv){
  q=atoi(argv[1]); k=atoi(argv[2]); int target=atoi(argv[3]); double secs=atof(argv[4]); rs^=(unsigned long long)atoi(argv[5])*2654435761ULL+1;
  n=1; for(int i=0;i<k;i++) n*=q;
  cnt=(int*)calloc(n,sizeof(int)); dbl=(int*)calloc(n,sizeof(int)); inS=(int*)calloc(n,sizeof(int)); S=(int*)malloc(sizeof(int)*(target+2));
  t=0; cost=0;
  while(t<target){int x=rnd()%n; if(!inS[x]) do_add(x);}
  clock_t st=clock(); double T=1.0; long it=0; long best=cost;
  while(cost>0){
    it++;
    if((it&1023)==0){ if((double)(clock()-st)/CLOCKS_PER_SEC>secs) break; T*=0.9995; if(T<0.05)T=0.05;}
    int idx=rnd()%t; int x=S[idx];
    long dr=delta_remove(x);
    // try a few candidates
    int besty=-1; long bd=1L<<60;
    do_remove(idx);
    for(int c=0;c<16;c++){int y=rnd()%n; if(inS[y]||y==x) continue; long da=delta_add(y); if(da<bd){bd=da;besty=y;}}
    long tot=dr+bd;
    if(besty>=0 && (tot<=0 || exp(-tot/T) > (rnd()%1000000)/1e6)) do_add(besty); else do_add(x);
    if(cost<best){best=cost;}
  }
  if(cost==0){
    if(full_cost()!=0){printf("BUG\n");return 1;}
    printf("FOUND q=%d k=%d t=%d its=%ld time=%.1f\n",q,k,t,it,(double)(clock()-st)/CLOCKS_PER_SEC);
    for(int i=0;i<t;i++) printf("%d ",S[i]); printf("\n");
    return 0;}
  printf("FAIL q=%d k=%d t=%d best=%ld\n",q,k,target,best); return 2;
}

static int *used,*neg; static long nodes;
static int sub_(int a,int b){int r=0,m=1;for(int i=0;i<k;i++){r+=(((a%q)-(b%q)+q)%q)*m;m*=q;a/=q;b/=q;}return r;}
static int rec(int d,int start){ nodes++;
  if(d==t){for(int i=0;i<t;i++)printf("%d ",S[i]);printf("\n");return 1;}
  if(n-start < t-d) return 0;
  for(int x=start;x<n;x++){
    int ok=1,j;
    for(j=0;j<d;j++){int e=sub_(x,S[j]); if(used[e]){ok=0;break;} used[e]=1;used[neg[e]]=1;}
    if(ok){ // check the two marks for same e (e == -e impossible for odd)
      S[d]=x; if(rec(d+1,x+1)) return 1;}
    for(int i=0;i<j;i++){int e=sub_(x,S[i]); used[e]=0;used[neg[e]]=0;}
  }
  return 0;}
static int exact_main(int c,char**v){q=atoi(v[1]);k=atoi(v[2]);t=atoi(v[3]);n=1;for(int i=0;i<k;i++)n*=q;
  S=(int*)malloc(4*(t+2));used=(int*)calloc(n,4);neg=(int*)malloc(4*n);for(int i=0;i<n;i++)neg[i]=sub_(0,i);
  S[0]=0; int r;
  if(c==5 && atoi(v[4])==1){used[1]=1;used[neg[1]]=1;S[1]=1;r=rec(2,2);} else r=rec(1,1); printf("q=%d k=%d t=%d %s nodes=%ld\n",q,k,t,r?"EXISTS":"NONE",nodes); return 0;}

int main(int argc,char**argv){
  if(argc>1 && !strcmp(argv[1],"local") && argc==7) return local_main(argc-1,argv+1);
  if(argc>1 && !strcmp(argv[1],"exact") && (argc==5 || argc==6)) return exact_main(argc-1,argv+1);
  fprintf(stderr,"use: local q k t seconds seed | exact q k t [1]\n"); return 64;
}
