// Exact search in (Z/8)^3, seen as the Galois ring GR(8,3): Sidon sets in the sense of Babai and
// Sos (a + b = c + d forces equal pairs up to order, or a = b and c = d) of at least T elements
// that are kept by a given automorphism. Depth-first search over the unions of its orbits.
//
// Usage: g++ -O2 -o sym scripts/sidon_babai_sos_symmetric.cpp
//        ./sym T [MODE]   MODE 0: Frobenius (order 3); 4: multiplication by the Teichmuller unit
//                         (order 7); 1: x -> 5x; 2: x -> 3x; 3: x -> -x (order 2)
// ./sym 22 0 and ./sym 22 4 finish and find no set of 22; ./sym 21 0 finds the set of 21.
// Notes: notes/problems/green31-above-cube-root.md, "The other direction".
#include <bits/stdc++.h>
using namespace std;
int k=3,q=8,n=512; vector<int> g;
static inline int addp(int a,int b){int r=0;for(int i=0;i<k;i++)r|=((((a>>(3*i))&7)+((b>>(3*i))&7))&7)<<(3*i);return r;}
int mulx(int a){int c=(a>>(3*(k-1)))&7; int w=(a<<3)&((1<<(3*k))-1); int r=0; for(int i=0;i<k;i++){int v=(((w>>(3*i))&7)-c*g[i])&7; r|=v<<(3*i);} return r;}
int smul(int s,int a){int r=0;for(int i=0;i<k;i++)r|=((((a>>(3*i))&7)*s)&7)<<(3*i);return r;}
int addt[512][512]; vector<int> S; int P[512],D[512]; int T; long nodes=0; int best=0;
vector<vector<int>> orbs;
bool canAdd(const vector<int>&o){ static int tp[64]; int nt=0; bool ok=true;
  auto mark=[&](int s)->bool{ if(P[s]!=0||D[s]!=0) return false; P[s]=-1; tp[nt++]=s; return true; };
  for(size_t i=0;i<o.size()&&ok;i++){ for(int b:S){ if(!mark(addt[o[i]][b])){ok=false;break;} } for(size_t j=0;j<i&&ok;j++){ if(!mark(addt[o[i]][o[j]])){ok=false;break;} } }
  if(ok) for(int a:o){ int d=addt[a][a]; if(P[d]!=0){ok=false;break;} }
  for(int i=0;i<nt;i++)P[tp[i]]=0; return ok; }
void ins(const vector<int>&o){ for(int a:o){ for(int b:S)P[addt[a][b]]++; D[addt[a][a]]++; S.push_back(a);} }
void del(const vector<int>&o){ for(size_t i=0;i<o.size();i++){ int a=S.back(); S.pop_back(); for(int b:S)P[addt[a][b]]--; D[addt[a][a]]--; } }
void dfs(vector<int>&C){ nodes++; if((int)S.size()>best){best=S.size(); printf("size %d:",best); for(int x:S)printf(" %d%d%d",x&7,(x>>3)&7,x>>6); puts(""); fflush(stdout);} 
  int pot=0; for(int c:C)pot+=orbs[c].size(); if((int)S.size()+pot<T)return;
  for(size_t i=0;i<C.size();i++){ if((int)S.size()+pot<T)return; const vector<int>&o=orbs[C[i]]; pot-=o.size(); ins(o); vector<int> C2; for(size_t j=i+1;j<C.size();j++)if(canAdd(orbs[C[j]]))C2.push_back(C[j]); dfs(C2); del(o); } }
int main(int argc,char**argv){ T=atoi(argv[1]); int mode=argc>2?atoi(argv[2]):0;
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)addt[a][b]=addp(a,b);
  vector<int> f={1,1,0,1}; bool okg=false;
  for(int L=0;L<64&&!okg;L++){ g.assign(4,1); for(int i=0;i<3;i++)g[i]=(f[i]+2*((L>>(2*i))&3))&7; int v=1; for(int i=0;i<7;i++)v=mulx(v); if(v==1)okg=true; }
  // powers of y
  vector<int> yp(8); yp[0]=1; for(int i=1;i<8;i++)yp[i]=mulx(yp[i-1]);
  auto frob=[&](int a){ int r=0; for(int i=0;i<3;i++){ int c=(a>>(3*i))&7; r=addp(r,smul(c,yp[(2*i)%7])); } return r; };
  auto phi=[&](int a){ if(mode==0)return frob(a); if(mode==4)return mulx(a); if(mode==1)return smul(5,a); if(mode==2)return smul(3,a); return smul(7,a); };
  // check automorphism additive
  for(int a=0;a<n;a++)for(int b=0;b<n;b+=37) if(phi(addp(a,b))!=addp(phi(a),phi(b))){puts("not additive");return 1;}
  vector<int> id(n,-1); for(int x=0;x<n;x++) if(id[x]<0){ vector<int> o; int v=x; while(id[v]<0){id[v]=orbs.size();o.push_back(v);v=phi(v);} orbs.push_back(o);} 
  map<int,int> sz; for(auto&o:orbs)sz[o.size()]++; for(auto&p:sz)printf("orbits of size %d: %d\n",p.first,p.second);
  vector<int> C; for(size_t o=0;o<orbs.size();o++) if(canAdd(orbs[o])) C.push_back(o);
  // larger orbits first
  stable_sort(C.begin(),C.end(),[&](int a,int b){return orbs[a].size()>orbs[b].size();});
  printf("admissible orbits: %zu\n",C.size()); fflush(stdout);
  dfs(C); printf("mode %d T=%d: best size %d, nodes %ld\n",mode,T,best,nodes);
}
