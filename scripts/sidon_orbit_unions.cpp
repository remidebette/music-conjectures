// (Z/8)^K, Sidon sets in the sense of Babai and Sos that are kept by a given symmetry x -> A x:
// such a set is a union of orbits. Random filling by whole orbits, then moves that remove a few
// orbits and fill again (kept when not smaller).
// Usage: g++ -O2 -o orbsearch scripts/sidon_orbit_unions.cpp
//        ./orbsearch K SECONDS SEED a11 a12 ... aKK      (the matrix A, row by row, modulo 8)
#include <bits/stdc++.h>
using namespace std;
int K,MASK; static inline int add(int a,int b){return (a+b)&MASK;}
int P[65536],D[65536]; bool in[65536]; vector<int> S;
bool can(int x){ if(in[x]||P[add(x,x)])return false; for(int b:S){int s=add(x,b); if(P[s]||D[s])return false;} return true; }
void ins(int x){ for(int b:S)P[add(x,b)]++; D[add(x,x)]++; S.push_back(x); in[x]=true; }
void del(int x){ for(size_t i=0;i<S.size();i++)if(S[i]==x){S[i]=S.back();S.pop_back();break;} in[x]=false; for(int b:S)P[add(x,b)]--; D[add(x,x)]--; }
int main(int argc,char**argv){ K=atoi(argv[1]); double secs=atof(argv[2]); mt19937 rng(atoi(argv[3]));
  int A[4][4]; for(int i=0;i<K;i++)for(int j=0;j<K;j++)A[i][j]=atoi(argv[4+i*K+j]);
  MASK=0; for(int i=0;i<K;i++)MASK|=7<<(4*i);
  auto img=[&](int x){int y=0;for(int i=0;i<K;i++){int s=0;for(int j=0;j<K;j++)s+=A[i][j]*((x>>(4*j))&7);y|=(s&7)<<(4*i);}return y;};
  int n=1;for(int i=0;i<K;i++)n*=8; vector<vector<int>> orb; vector<char> seen(65536,0); map<int,int> sizes;
  for(int g=0;g<n;g++){int p=0,t=g;for(int i=0;i<K;i++){p|=(t%8)<<(4*i);t/=8;} if(seen[p])continue; vector<int> o; int x=p; do{o.push_back(x);seen[x]=1;x=img(x);}while(x!=p&&o.size()<100000); orb.push_back(o); sizes[o.size()]++; }
  fprintf(stderr,"orbits:"); for(auto&kv:sizes)fprintf(stderr," %d of size %d,",kv.second,kv.first); fprintf(stderr,"\n");
  vector<int> order(orb.size()); iota(order.begin(),order.end(),0); vector<int> chosen;
  auto tryOrbit=[&](int o){ size_t k=0; for(;k<orb[o].size();k++){ if(!can(orb[o][k]))break; ins(orb[o][k]); } if(k<orb[o].size()){ for(size_t j=0;j<k;j++)del(orb[o][j]); return false;} return true; };
  auto fill=[&](){ shuffle(order.begin(),order.end(),rng); for(int o:order){ if(in[orb[o][0]])continue; if(tryOrbit(o))chosen.push_back(o);} };
  fill(); size_t best=S.size(); auto t0=chrono::steady_clock::now(); long it=0; vector<int> bestSet=S;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    it++; vector<int> save=chosen; size_t old=S.size(); int r=1+rng()%4;
    for(int j=0;j<r&&!chosen.empty();j++){ int i=rng()%chosen.size(); for(int x:orb[chosen[i]])del(x); chosen[i]=chosen.back(); chosen.pop_back(); }
    fill();
    if(S.size()<old){ for(int o:chosen)for(int x:orb[o])del(x); chosen.clear(); for(int o:save){ for(int x:orb[o])ins(x); chosen.push_back(o);} }
    if(S.size()>best){best=S.size();bestSet=S;}
    if(it%20000==0 && rng()%4==0){ for(int o:chosen)for(int x:orb[o])del(x); chosen.clear(); fill(); }   // restart
  }
  printf("best=%zu moves=%ld :",best,it); for(int x:bestSet){printf(" ");for(int i=0;i<K;i++)printf("%d",(x>>(4*i))&7);} printf("\n");
}
