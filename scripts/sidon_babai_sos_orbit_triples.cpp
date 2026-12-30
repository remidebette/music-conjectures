// Unions of orbits of the Teichmuller units in the Galois ring GR(8, k), additive group (Z/8)^k:
// the complete list of the sets T* u bT* u cT* that are Sidon sets in the sense of Babai and Sos
// (a + b = c + d forces equal pairs up to order, or a = b and c = d), whether 0 can be added, and
// the sets of four orbits. T* is the orbit of 1. An orbit is named by the Teichmuller digits of
// one of its elements: "U(i,j)" for the unit 1 + 2 y^i + 4 y^j (-1 for a digit 0), "E(j)" for
// 2 (1 + 2 y^j), "F" for 4; y is a root of unity of order 2^k - 1.
//
// Usage: g++ -O2 -o triples scripts/sidon_babai_sos_orbit_triples.cpp
//        ./triples K [VERBOSE]      K = 2..7; VERBOSE 1 lists the first sets, 2 also the pairs
// Notes: notes/problems/green31-above-cube-root.md, "The other direction".
#include <bits/stdc++.h>
using namespace std;
int k,q,n; vector<int> g;
static inline int addp(int a,int b){int r=0;for(int i=0;i<k;i++)r|=((((a>>(3*i))&7)+((b>>(3*i))&7))&7)<<(3*i);return r;}
int negp(int a){int r=0;for(int i=0;i<k;i++)r|=((8-((a>>(3*i))&7))&7)<<(3*i);return r;}
int mulx(int a){int c=(a>>(3*(k-1)))&7; int w=(a<<3)&((1<<(3*k))-1); int r=0; for(int i=0;i<k;i++){int v=(((w>>(3*i))&7)-c*g[i])&7; r|=v<<(3*i);} return r;}
vector<int> P,D,S;
bool canAddOrbit(const vector<int>&o, vector<int>&tp){ bool ok=true; tp.clear();
  auto mark=[&](int s)->bool{ if(P[s]!=0||D[s]!=0) return false; P[s]=-1; tp.push_back(s); return true; };
  for(size_t i=0;i<o.size()&&ok;i++){ for(int b:S){ if(!mark(addp(o[i],b))){ok=false;break;} } for(size_t j=0;j<i&&ok;j++){ if(!mark(addp(o[i],o[j]))){ok=false;break;} } }
  if(ok) for(int a:o){ int d=addp(a,a); if(P[d]!=0){ok=false;break;} }
  for(int s:tp)P[s]=0; return ok; }
void insOrbit(const vector<int>&o){ for(int a:o){ for(int b:S)P[addp(a,b)]++; D[addp(a,a)]++; S.push_back(a);} }
void delOrbit(const vector<int>&o){ for(int i=o.size()-1;i>=0;i--){ int a=S.back(); S.pop_back(); for(int b:S)P[addp(a,b)]--; D[addp(a,a)]--; } }
int main(int argc,char**argv){ k=atoi(argv[1]); int verbose=argc>2?atoi(argv[2]):0; q=1<<k; n=1<<(3*k);
  map<int,vector<int>> prim={{2,{1,1,1}},{3,{1,1,0,1}},{4,{1,1,0,0,1}},{5,{1,0,1,0,0,1}},{6,{1,1,0,0,0,0,1}},{7,{1,1,0,0,0,0,0,1}}};
  vector<int> f=prim[k]; bool okg=false;
  for(int L=0;L<(1<<(2*k))&&!okg;L++){ g.assign(k+1,1); for(int i=0;i<k;i++)g[i]=(f[i]+2*((L>>(2*i))&3))&7; int v=1; for(int i=0;i<q-1;i++)v=mulx(v); if(v==1)okg=true; }
  vector<int> orbid(n,-1); vector<vector<int>> orbs;
  for(int x=1;x<n;x++) if(orbid[x]<0){ vector<int> o; int v=x; while(orbid[v]<0){orbid[v]=orbs.size();o.push_back(v);v=mulx(v);} orbs.push_back(o);} 
  // Teichmuller digits
  vector<int> teich(q-1); {int v=1; for(int i=0;i<q-1;i++){teich[i]=v;v=mulx(v);} }
  int mask2=0; for(int i=0;i<k;i++)mask2|=1<<(3*i);
  map<int,int> res2exp; for(int i=0;i<q-1;i++)res2exp[teich[i]&mask2]=i;
  auto half=[&](int a){int r=0;for(int i=0;i<k;i++)r|=(((a>>(3*i))&7)>>1)<<(3*i);return r;};
  auto digits=[&](int c,int d[3]){ for(int t=0;t<3;t++){ int r=c&mask2; if(r==0){d[t]=-1;} else {d[t]=res2exp[r]; c=addp(c,negp(teich[d[t]]));} c=half(c);} };
  auto name=[&](int o)->string{ int d[3]; // normalise: find element of orbit with leading digit exponent 0
    for(int x:orbs[o]){ digits(x,d); char buf[64]; if(d[0]==0){sprintf(buf,"U(%d,%d)",d[1],d[2]);return buf;} if(d[0]==-1&&d[1]==0){sprintf(buf,"E(%d)",d[2]);return buf;} if(d[0]==-1&&d[1]==-1&&d[2]==0)return "F"; } return "?"; };
  P.assign(n,0);D.assign(n,0); vector<int> tp; int T=orbid[1]; insOrbit(orbs[T]);
  vector<int> good2; for(size_t o=0;o<orbs.size();o++) if((int)o!=T && canAddOrbit(orbs[o],tp)) good2.push_back(o);
  printf("k=%d orbits %zu; orbits b with T u bT Sidon: %zu\n",k,orbs.size(),good2.size());
  if(verbose>=2){ for(int o:good2)printf("%s ",name(o).c_str()); puts(""); }
  long ntri=0,ntri0=0,nquad=0,nalltri=0,nall4tri=0; set<pair<int,int>> triset; vector<vector<int>> thirdsOf(good2.size()); int shown=0; vector<int> z={0}; map<string,long> types;
  for(size_t a=0;a<good2.size();a++){ insOrbit(orbs[good2[a]]); vector<int> thirds;
    for(size_t b=a+1;b<good2.size();b++) if(canAddOrbit(orbs[good2[b]],tp)) thirds.push_back(good2[b]);
    thirdsOf[a]=thirds; for(int t3:thirds)triset.insert({good2[a],t3}); for(size_t x=0;x<thirds.size();x++){ ntri++; insOrbit(orbs[thirds[x]]); bool z0=canAddOrbit(z,tp); if(z0)ntri0++;
      string na=name(good2[a]), nb=name(thirds[x]); string ty=string(1,na[0])+string(1,nb[0]); types[ty]++;
      if(verbose&&shown<verbose*20){printf("  T, %s, %s  zero:%d\n",na.c_str(),nb.c_str(),(int)z0);shown++;}
      for(size_t y=x+1;y<thirds.size();y++) if(canAddOrbit(orbs[thirds[y]],tp)){ nquad++; if(nquad<=5)printf("  FOUR: T, %s, %s, %s\n",na.c_str(),nb.c_str(),name(thirds[y]).c_str()); }
      delOrbit(orbs[thirds[x]]); }
    delOrbit(orbs[good2[a]]); }
  for(size_t a=0;a<good2.size();a++){auto&th=thirdsOf[a]; for(size_t x=0;x<th.size();x++)for(size_t y=x+1;y<th.size();y++) if(triset.count({min(th[x],th[y]),max(th[x],th[y])})) nalltri++;}
  printf("sets {T,b,c,d} with {T,b,c},{T,b,d},{T,c,d} all Sidon: %ld\n",nalltri);
  printf("triples {T,b,c}: %ld (with 0 too: %ld); quadruples {T,b,c,d}: %ld\n",ntri,ntri0,nquad);
  for(auto&p:types)printf("  type %s: %ld\n",p.first.c_str(),p.second);
}
