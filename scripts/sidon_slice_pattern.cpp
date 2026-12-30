// (Z/8)^4, Sidon sets in the sense of Babai and Sos, built by a rule: one pattern B of M elements of
// (Z/8)^3, and for each value d of the last digit the slice { (A_d b + t_d, d) : b in B } with A_d an
// invertible matrix and t_d a shift. The search (simulated annealing) is over B, the A_d and the
// t_d, and counts the forbidden coincidences of sums; 0 means a Sidon set of 8 M elements.
// Usage: g++ -O2 -o slices scripts/sidon_slice_pattern.cpp
//        ./slices M SECONDS SEED [T0]
#include <bits/stdc++.h>
using namespace std;
const int MASK=0x7777; static inline int add(int a,int b){return (a+b)&MASK;}
int Pc[65536],Dc[65536]; mt19937 rng; int M;
struct St{ int B[16][3]; int A[8][3][3]; int t[8][3]; };
bool inv2(int A[3][3]){ int r[3]; for(int i=0;i<3;i++){r[i]=0;for(int j=0;j<3;j++)r[i]|=(A[i][j]&1)<<j;}
  int rank=0; for(int c=0;c<3;c++){int p=-1;for(int i=rank;i<3;i++)if(r[i]>>c&1){p=i;break;} if(p<0)return false; swap(r[rank],r[p]); for(int i=0;i<3;i++)if(i!=rank&&(r[i]>>c&1))r[i]^=r[rank]; rank++;} return true; }
int build(const St&s,int*E){ int n=0; for(int d=0;d<8;d++)for(int b=0;b<M;b++){ int y=d<<12; for(int i=0;i<3;i++){int v=s.t[d][i];for(int j=0;j<3;j++)v+=s.A[d][i][j]*s.B[b][j]; y|=(v&7)<<(4*i);} E[n++]=y;} return n; }
long cost(const St&s){ int E[128]; int n=build(s,E); static int touched[16384]; int nt=0; long c=0;
  sort(E,E+n); for(int i=1;i<n;i++) if(E[i]==E[i-1]) c+=50;             // a repeated element
  for(int i=0;i<n;i++){ int s2=add(E[i],E[i]); if(!Pc[s2]&&!Dc[s2])touched[nt++]=s2; Dc[s2]++; }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ int su=add(E[i],E[j]); if(!Pc[su]&&!Dc[su])touched[nt++]=su; Pc[su]++; }
  for(int k=0;k<nt;k++){ int su=touched[k]; long p=Pc[su],d=Dc[su]; c+=p*(p-1)/2+p*d; Pc[su]=Dc[su]=0; }
  return c; }
int main(int argc,char**argv){ if(argc<4){fprintf(stderr,"usage: slices M SECONDS SEED [T0]\n");return 2;}
  M=atoi(argv[1]); double secs=atof(argv[2]); rng.seed(atoi(argv[3])); double T0=argc>4?atof(argv[4]):1.5;
  St s; for(int b=0;b<M;b++)for(int j=0;j<3;j++)s.B[b][j]=b?rng()%8:0;
  for(int d=0;d<8;d++){ do{for(int i=0;i<3;i++)for(int j=0;j<3;j++)s.A[d][i][j]=rng()%8;}while(!inv2(s.A[d])); for(int i=0;i<3;i++)s.t[d][i]=rng()%8; }
  long c=cost(s), best=c; St bs=s; auto t0=chrono::steady_clock::now(); long it=0; double el=0;
  while(c>0){ if((it&1023)==0){ el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs)break; }
    it++; double T=T0*pow(0.02/T0,el/secs); St n=s; int kind=rng()%10, d=rng()%8;
    if(kind<1){ do{for(int i=0;i<3;i++)for(int j=0;j<3;j++)n.A[d][i][j]=rng()%8;}while(!inv2(n.A[d])); }
    else if(kind<5){ n.A[d][rng()%3][rng()%3]=rng()%8; if(!inv2(n.A[d]))continue; }
    else if(kind<8){ n.t[d][rng()%3]=rng()%8; }
    else { n.B[1+rng()%(M-1)][rng()%3]=rng()%8; }
    long nc=cost(n);
    if(nc<=c || exp((c-nc)/T)*4294967296.0>rng()){ s=n;c=nc; if(c<best){best=c;bs=s;} }
  }
  printf("M=%d size=%d iterations=%ld final=%ld best=%ld\n",M,8*M,it,c,best);
  if(best==0){ int E[128]; int n=build(bs,E); printf("FOUND:"); for(int i=0;i<n;i++){printf(" ");for(int k=0;k<4;k++)printf("%d",(E[i]>>(4*k))&7);} printf("\n"); }
}
