// (Z/8)^K (K at most 10; compile with -DLOGSZ=27 or 30 for K = 9 or 10), Sidon sets in the sense of Babai and Sos that are kept by given symmetries
// x -> A x: such a set is a union of orbits of the group they generate. Random filling by whole orbits, then moves that remove a few
// orbits and fill again (kept when not smaller).
// Usage: g++ -O2 -o orbsearch scripts/sidon_orbit_unions.cpp
//        (SIDON_OUT=FILE in the environment: write each new best set to FILE)
//        (SIDON_START=FILE in the environment: start from the words of K digits in FILE)
//        ./orbsearch K SECONDS SEED a11 a12 ... aKK [b11 ...]   (one or more matrices, row by row, modulo 8)
#include <bits/stdc++.h>
using namespace std;
#ifndef LOGSZ
#define LOGSZ 24
#endif
int K,MASK; const int EVEN=0707070707, ODD=07070707070;   // elements: 3 bits per digit
static inline int add(int a,int b){return ((((a&EVEN)+(b&EVEN))&EVEN)|(((a&ODD)+(b&ODD))&ODD))&MASK;}
const int SZ=1<<LOGSZ; unsigned char P[SZ]; unsigned short D[SZ]; bool in[SZ]; vector<int> S;
unsigned long long occ[SZ/64];   // one bit per sum that is taken: the test of a candidate stays in the cache
static inline void upd(int s){ if(P[s]||D[s])occ[s>>6]|=1ULL<<(s&63); else occ[s>>6]&=~(1ULL<<(s&63)); }
bool can(int x){ if(in[x]||P[add(x,x)])return false; for(int b:S){int s=add(x,b); if(occ[s>>6]>>(s&63)&1)return false;} return true; }
void ins(int x){ for(int b:S){int s=add(x,b);P[s]++;upd(s);} D[add(x,x)]++; upd(add(x,x)); S.push_back(x); in[x]=true; }
void del(int x){ for(size_t i=0;i<S.size();i++)if(S[i]==x){S[i]=S.back();S.pop_back();break;} in[x]=false; for(int b:S){int s=add(x,b);P[s]--;upd(s);} D[add(x,x)]--; upd(add(x,x)); }
int main(int argc,char**argv){ K=atoi(argv[1]); double secs=atof(argv[2]); mt19937 rng(atoi(argv[3]));
  int NG=(argc-4)/(K*K); static int A[8][10][10]; for(int g=0;g<NG;g++)for(int i=0;i<K;i++)for(int j=0;j<K;j++)A[g][i][j]=atoi(argv[4+g*K*K+i*K+j]);
  MASK=(1<<(3*K))-1;
  static int COL[8][10][8]; for(int g=0;g<NG;g++)for(int j=0;j<K;j++)for(int d=0;d<8;d++){int y=0;for(int i=0;i<K;i++)y|=((A[g][i][j]*d)&7)<<(3*i);COL[g][j][d]=y;}
  auto img=[&](int g,int x){int y=0;for(int j=0;j<K;j++)y=add(y,COL[g][j][(x>>(3*j))&7]);return y;};
  long n=1;for(int i=0;i<K;i++)n*=8; vector<vector<int>> orb; vector<char> seen(SZ,0); map<int,int> sizes;
  for(long p=0;p<n;p++){ if(seen[p])continue; vector<int> o{(int)p}; seen[p]=1; for(size_t h=0;h<o.size();h++)for(int g2=0;g2<NG;g2++){int y=img(g2,o[h]); if(!seen[y]){seen[y]=1;o.push_back(y);}} orb.push_back(o); sizes[o.size()]++; }
  fprintf(stderr,"orbits:"); for(auto&kv:sizes)fprintf(stderr," %d of size %d,",kv.second,kv.first); fprintf(stderr,"\n");
  vector<int> order(orb.size()); iota(order.begin(),order.end(),0); vector<int> chosen;
  auto tryOrbit=[&](int o){ size_t k=0; for(;k<orb[o].size();k++){ if(!can(orb[o][k]))break; ins(orb[o][k]); } if(k<orb[o].size()){ for(size_t j=0;j<k;j++)del(orb[o][j]); return false;} return true; };
  vector<int> rep(orb.size()), wit(orb.size(),-1); for(size_t o=0;o<orb.size();o++)rep[o]=orb[o][0];
  // wit[o]: an element of the set that blocked the orbit o at its last test; while it still does, the orbit is skipped at once
  auto fill=[&](){ shuffle(order.begin(),order.end(),rng); for(int o:order){ int x=rep[o]; if(in[x])continue; int w=wit[o];
      if(w>=0&&in[w]){int s=add(x,w); if(occ[s>>6]>>(s&63)&1)continue;}
      if(!P[add(x,x)]){ bool blocked=false; for(int b:S){int s=add(x,b); if(occ[s>>6]>>(s&63)&1){wit[o]=b;blocked=true;break;}} if(blocked)continue; }
      if(tryOrbit(o))chosen.push_back(o);} };
  if(getenv("SIDON_START")){ ifstream f(getenv("SIDON_START")); string w; map<int,int> where; for(size_t o=0;o<orb.size();o++)for(int x:orb[o])where[x]=o;
    while(f>>w){ if((int)w.size()!=K||!isdigit(w[0]))continue; int x=0; for(int i=0;i<K;i++)x|=(w[i]-'0')<<(3*i); int o=where[x]; if(!in[orb[o][0]]&&tryOrbit(o))chosen.push_back(o); }
    fprintf(stderr,"start %zu\n",S.size()); }
  fill(); size_t best=S.size(); auto t0=chrono::steady_clock::now(); long it=0; vector<int> bestSet=S;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    it++; vector<int> save=chosen; size_t old=S.size(); int r=1+rng()%4;
    vector<int> gone; for(int j=0;j<r&&!chosen.empty();j++){ int i=rng()%chosen.size(); gone.push_back(chosen[i]); for(int x:orb[chosen[i]])del(x); chosen[i]=chosen.back(); chosen.pop_back(); } size_t kept=chosen.size();
    fill();
    if(S.size()<old){ for(size_t i=kept;i<chosen.size();i++)for(int x:orb[chosen[i]])del(x); for(int o:gone)for(int x:orb[o])ins(x); chosen=save; }   // undo only what changed
    if(S.size()>best){best=S.size();bestSet=S; if(getenv("SIDON_OUT")){FILE*f=fopen(getenv("SIDON_OUT"),"w"); fprintf(f,"best=%zu :",best); for(int x:bestSet){fprintf(f," ");for(int i=0;i<K;i++)fprintf(f,"%d",(x>>(3*i))&7);} fprintf(f,"\n"); fclose(f);} }
    if(!getenv("SIDON_START") && it%20000==0 && rng()%4==0){ for(int o:chosen)for(int x:orb[o])del(x); chosen.clear(); fill(); }   // restart
  }
  printf("best=%zu moves=%ld :",best,it); for(int x:bestSet){printf(" ");for(int i=0;i<K;i++)printf("%d",(x>>(3*i))&7);} printf("\n");
}
