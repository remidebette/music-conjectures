// Exact search: is there a Babai-Sos Sidon set of size T in (Z/8)^3 ?  WLOG it contains 0 and e1
// (translation, automorphisms, and a set inside a coset of 2G has at most 8 elements).
// DFS over candidates in increasing order, pruning by |S|+|C|<T and by a count of the differences
// that can still be used: T(T-1) <= #(values x that are a difference of two elements of S u C),
// where an element of order 2 counts twice.
// usage: sidon_babai_sos_exact T seconds
#include <bits/stdc++.h>
using namespace std;
const int n=512; int addt[n][n],negt[n]; int T; long nodes=0; double secs; chrono::steady_clock::time_point t0;
vector<int> S; int P[n],D[n]; bool found=false, timeout=false;
static inline int sub(int a,int b){return addt[a][negt[b]];}
bool can(int x){int dx=addt[x][x]; if(P[dx])return false; for(int b:S){int s=addt[x][b]; if(P[s]||D[s])return false;} return true;}
void ins(int x){for(int b:S)P[addt[x][b]]++; D[addt[x][x]]++; S.push_back(x);}
void del(){int x=S.back();S.pop_back();for(int b:S)P[addt[x][b]]--;D[addt[x][x]]--;}
int order2[n];
void dfs(vector<int>&C){
  if(found||timeout)return; nodes++;
  if((nodes&0xfffff)==0 && chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs){timeout=true;return;}
  if((int)S.size()>=T){found=true;printf("FOUND:");for(int x:S)printf(" %d%d%d",x&7,(x>>3)&7,x>>6);printf("\n");return;}
  if((int)(S.size()+C.size())<T)return;
  if(C.size()<=150){ // difference budget
    static int mark[n]; static int stamp=0; stamp++; int alive=0; vector<int> A=S; A.insert(A.end(),C.begin(),C.end());
    for(size_t i=0;i<A.size();i++)for(size_t j=0;j<A.size();j++)if(i!=j){int x=sub(A[i],A[j]); if(mark[x]!=stamp){mark[x]=stamp;alive+=order2[x]?2:1;}}
    if(alive<T*(T-1))return;
  }
  for(size_t i=0;i<C.size();i++){
    if((int)(S.size()+C.size()-i)<T)return;
    int x=C[i]; ins(x); vector<int> C2; C2.reserve(C.size()-i);
    for(size_t j=i+1;j<C.size();j++)if(can(C[j]))C2.push_back(C[j]);
    dfs(C2); del(); if(found||timeout)return;
  }
}
int main(int argc,char**argv){T=atoi(argv[1]);secs=atof(argv[2]);t0=chrono::steady_clock::now();
  for(int a=0;a<n;a++){for(int b=0;b<n;b++){int r=0;for(int i=0;i<3;i++)r|=((((a>>(3*i))&7)+((b>>(3*i))&7))&7)<<(3*i);addt[a][b]=r;}}
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(addt[a][b]==0)negt[a]=b;
  for(int a=0;a<n;a++)order2[a]=(a!=0&&addt[a][a]==0);
  ins(0);ins(1); vector<int> C; for(int x=2;x<n;x++)if(can(x))C.push_back(x);
  fprintf(stderr,"candidates after {0,e1}: %zu\n",C.size());
  dfs(C); printf("T=%d %s nodes=%ld time=%.0fs\n",T,found?"EXISTS":(timeout?"TIMEOUT":"NONE"),nodes,chrono::duration<double>(chrono::steady_clock::now()-t0).count());}
