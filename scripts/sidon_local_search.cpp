// Large Sidon sets (Babai-Sos) in Z/m1 x ... x Z/mj: random greedy, then remove one to three elements and refill,
// keeping the result when it is not smaller. Prints the largest size reached. A lower bound only.
// g++ -O2 -o sidon_local_search sidon_local_search.cpp; ./sidon_local_search SECONDS SEED m1 m2 ...
// With 50 s and seed 1: 8 8 8 8 -> 40, 4 4 4 4 4 4 -> 40, 4096 -> 40, 16 16 16 -> 40, 8 8 8 4 2 -> 41, 2^12 -> 56;
// with 8 s: 8 8 8 -> 18, 512 -> 18, 2^9 -> 24, 8 8 -> 8, 64 -> 8. The numbers depend on the machine's speed.
#include <bits/stdc++.h>
using namespace std;
int N; vector<int> mods; vector<int> ADD; // ADD[a*N+b]
vector<int> cnt, dbl; vector<int> S; vector<char> in;
inline int add(int a,int b){return ADD[a*N+b];}
bool can(int x){ if(in[x]) return false; if(cnt[add(x,x)]) return false;
  for(int s:S){int v=add(x,s); if(cnt[v]||dbl[v]) return false;} return true;}
void ins(int x){ for(int s:S) cnt[add(x,s)]++; dbl[add(x,x)]++; S.push_back(x); in[x]=1;}
void del(int idx){ int x=S[idx]; S[idx]=S.back(); S.pop_back(); in[x]=0; dbl[add(x,x)]--; for(int s:S) cnt[add(x,s)]--; }
int main(int argc,char**argv){
  double secs=atof(argv[1]); mt19937 rng(atoi(argv[2]));
  for(int i=3;i<argc;i++) mods.push_back(atoi(argv[i]));
  N=1; for(int m:mods) N*=m;
  ADD.resize((size_t)N*N);
  auto dec=[&](int a){vector<int> v; for(int m:mods){v.push_back(a%m); a/=m;} return v;};
  vector<vector<int>> D(N); for(int a=0;a<N;a++) D[a]=dec(a);
  for(int a=0;a<N;a++) for(int b=0;b<N;b++){int r=0,mul=1; for(size_t i=0;i<mods.size();i++){r+=((D[a][i]+D[b][i])%mods[i])*mul; mul*=mods[i];} ADD[(size_t)a*N+b]=r;}
  cnt.assign(N,0); dbl.assign(N,0); in.assign(N,0);
  vector<int> order(N); iota(order.begin(),order.end(),0);
  auto fill=[&](){ shuffle(order.begin(),order.end(),rng); for(int x:order) if(can(x)) ins(x); };
  fill(); int best=S.size();
  auto t0=chrono::steady_clock::now();
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    vector<int> saved=S; int r=1+rng()%3;
    for(int i=0;i<r&&!S.empty();i++) del(rng()%S.size());
    fill();
    if((int)S.size()<(int)saved.size()){ // revert
      while(!S.empty()) del(S.size()-1); for(int x:saved) ins(x); }
    best=max(best,(int)S.size());
  }
  printf("%d",best); return 0;
}
