// (Z/6)^4 = (Z/2)^4 x (Z/3)^4: Babai-Sos Sidon sets that are unions of orbits of given matrices mod 6.
// Usage: g++ -O2 -o orbmix scripts/sidon_orbit_unions_mixed.cpp ; ./orbmix SECONDS SEED m11 m12 ... m44 [more matrices]   (row by row, modulo 6)
#include <bits/stdc++.h>
using namespace std;
const int K=4,N=1296; int ADD[N][N]; int P[N],D[N]; bool in[N]; vector<int> S;
bool can(int x){ if(in[x]||P[ADD[x][x]])return false; for(int b:S){int s=ADD[x][b]; if(P[s]||D[s])return false;} return true; }
void ins(int x){ for(int b:S)P[ADD[x][b]]++; D[ADD[x][x]]++; S.push_back(x); in[x]=true; }
void del(int x){ for(size_t i=0;i<S.size();i++)if(S[i]==x){S[i]=S.back();S.pop_back();break;} in[x]=false; for(int b:S)P[ADD[x][b]]--; D[ADD[x][x]]--; }
int main(int argc,char**argv){ double secs=atof(argv[1]); mt19937 rng(atoi(argv[2])); int NG=(argc-3)/16; int A[8][4][4];
  for(int g=0;g<NG;g++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)A[g][i][j]=atoi(argv[3+g*16+i*4+j]);
  auto dig=[](int x,int i){for(int j=0;j<i;j++)x/=6;return x%6;};
  for(int a=0;a<N;a++)for(int b=0;b<N;b++){int s=0,m=1;for(int i=0;i<4;i++){s+=((dig(a,i)+dig(b,i))%6)*m;m*=6;}ADD[a][b]=s;}
  auto img=[&](int g,int x){int y=0,m=1;for(int i=0;i<4;i++){int s=0;for(int j=0;j<4;j++)s+=A[g][i][j]*dig(x,j);y+=(s%6)*m;m*=6;}return y;};
  vector<vector<int>> orb; vector<char> seen(N,0); map<int,int> sizes;
  for(int p=0;p<N;p++){ if(seen[p])continue; vector<int> o{p}; seen[p]=1; for(size_t h=0;h<o.size();h++)for(int g=0;g<NG;g++){int y=img(g,o[h]); if(!seen[y]){seen[y]=1;o.push_back(y);}} orb.push_back(o); sizes[o.size()]++; }
  fprintf(stderr,"orbits:"); for(auto&kv:sizes)fprintf(stderr," %d of size %d,",kv.second,kv.first); fprintf(stderr,"\n");
  vector<int> order(orb.size()); iota(order.begin(),order.end(),0); vector<int> chosen;
  auto tryOrbit=[&](int o){ size_t k=0; for(;k<orb[o].size();k++){ if(!can(orb[o][k]))break; ins(orb[o][k]); } if(k<orb[o].size()){ for(size_t j=0;j<k;j++)del(orb[o][j]); return false;} return true; };
  auto fill=[&](){ shuffle(order.begin(),order.end(),rng); for(int o:order){ if(in[orb[o][0]])continue; if(tryOrbit(o))chosen.push_back(o);} };
  fill(); size_t best=S.size(); auto t0=chrono::steady_clock::now(); long it=0; vector<int> bestSet=S;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    it++; vector<int> save=chosen; size_t old=S.size(); int r=1+rng()%4; vector<int> gone;
    for(int j=0;j<r&&!chosen.empty();j++){ int i=rng()%chosen.size(); gone.push_back(chosen[i]); for(int x:orb[chosen[i]])del(x); chosen[i]=chosen.back(); chosen.pop_back(); } size_t kept=chosen.size();
    fill();
    if(S.size()<old){ for(size_t i=kept;i<chosen.size();i++)for(int x:orb[chosen[i]])del(x); for(int o:gone)for(int x:orb[o])ins(x); chosen=save; }
    if(S.size()>best){best=S.size();bestSet=S;}
    if(it%20000==0 && rng()%4==0){ for(int o:chosen)for(int x:orb[o])del(x); chosen.clear(); fill(); }
  }
  printf("best=%zu moves=%ld :",best,it); for(int x:bestSet){printf(" ");for(int i=0;i<4;i++)printf("%d",dig(x,i));} printf("\n");
}
