// (Z/8)^4, Sidon sets in the sense of Babai and Sos: moves by a symmetry applied to a part of the set.
// One move: choose a part U of the set (a class modulo 2G, a few classes, or the elements with a
// given digit at a given place), replace it by its image under a random affine map x -> M x + t
// (M invertible; half of the time M = identity modulo 2 and t in 2G, so that classes are kept),
// drop the images that clash, fill the free elements in random order, keep the result if it is not
// smaller. Reports the best size and how many moves changed the set.
// Usage: g++ -O2 -o partsym scripts/sidon_partial_symmetry.cpp
//        ./partsym FILE|- SECONDS SEED      FILE: words of 4 digits 0..7 ("-": start from a random filling)
#include <bits/stdc++.h>
using namespace std;
const int K=4, MASK=0x7777;
static inline int add(int a,int b){return (a+b)&MASK;}
static inline int dig(int a,int i){return (a>>(4*i))&7;}
int P[65536],D[65536]; vector<int> S; bool in[65536]; vector<int> all;
bool can(int x){ if(in[x]||P[add(x,x)])return false; for(int b:S){int s=add(x,b); if(P[s]||D[s])return false;} return true; }
void ins(int x){ for(int b:S)P[add(x,b)]++; D[add(x,x)]++; S.push_back(x); in[x]=true; }
void delAt(int i){ int x=S[i]; S[i]=S.back(); S.pop_back(); in[x]=false; for(int b:S)P[add(x,b)]--; D[add(x,x)]--; }
void clearSet(){ while(!S.empty())delAt(S.size()-1); }
mt19937 rng;
void fill(){ shuffle(all.begin(),all.end(),rng); for(int x:all) if(can(x)) ins(x); }
bool invertible2(int M[4][4]){ int r[4]; for(int i=0;i<4;i++){r[i]=0;for(int j=0;j<4;j++)r[i]|=(M[i][j]&1)<<j;}
  int rank=0; for(int c=0;c<4;c++){int p=-1;for(int i=rank;i<4;i++)if(r[i]>>c&1){p=i;break;} if(p<0)return false; swap(r[rank],r[p]); for(int i=0;i<4;i++)if(i!=rank&&(r[i]>>c&1))r[i]^=r[rank]; rank++;} return true; }
int main(int argc,char**argv){ if(argc<4){fprintf(stderr,"usage: partsym FILE|- SECONDS SEED\n");return 2;}
  double secs=atof(argv[2]); rng.seed(atoi(argv[3]));
  for(int g=0;g<4096;g++){int p=0,t=g;for(int i=0;i<K;i++){p|=(t%8)<<(4*i);t/=8;}all.push_back(p);}
  if(string(argv[1])!="-"){ ifstream f(argv[1]); string w; while(f>>w){ if(w.size()!=K)continue; int x=0; for(int i=0;i<K;i++)x|=(w[i]-'0')<<(4*i); if(can(x))ins(x);} }
  fill(); size_t start=S.size(), best=start; vector<int> first=S; sort(first.begin(),first.end());
  auto t0=chrono::steady_clock::now(); long it=0,changed=0,kept=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    it++; vector<int> save=S;
    int kind=rng()%3; vector<int> U;
    if(kind==0){ int c=rng()%16; for(int x:S){int p=0;for(int i=0;i<K;i++)p|=(dig(x,i)&1)<<i; if(p==c)U.push_back(x);} }
    else if(kind==1){ int m=rng()%65536|1; for(int x:S){int p=0;for(int i=0;i<K;i++)p|=(dig(x,i)&1)<<i; if(m>>p&1) if(rng()%4==0||true) U.push_back(x);} if(U.size()>S.size()/2)U.resize(S.size()/2); }
    else { int i=rng()%K,d=rng()%8; for(int x:S)if(dig(x,i)==d)U.push_back(x); }
    if(U.empty())continue;
    int M[4][4],t[4]; bool keep=rng()%2;
    do{ for(int i=0;i<4;i++)for(int j=0;j<4;j++)M[i][j]=keep?((i==j)+2*(rng()%4))%8:rng()%8; }while(!invertible2(M));
    for(int i=0;i<4;i++)t[i]=keep?2*(rng()%4):rng()%8;
    for(int u:U){ for(size_t i=0;i<S.size();i++)if(S[i]==u){delAt(i);break;} }
    for(int u:U){ int y=0; for(int i=0;i<4;i++){int s=t[i];for(int j=0;j<4;j++)s+=M[i][j]*dig(u,j); y|=(s&7)<<(4*i);} if(can(y))ins(y); }
    fill();
    if(S.size()<save.size()){ clearSet(); for(int x:save)ins(x); }
    else { kept++; vector<int> a=S,b=save; sort(a.begin(),a.end()); sort(b.begin(),b.end()); if(a!=b)changed++; }
    if(S.size()>best){ best=S.size(); fprintf(stderr,"%zu at move %ld:",best,it); for(int x:S){fprintf(stderr," ");for(int i=0;i<K;i++)fprintf(stderr,"%d",dig(x,i));} fprintf(stderr,"\n"); }
  }
  vector<int> a=S; sort(a.begin(),a.end()); int common=0; for(int x:a) if(binary_search(first.begin(),first.end(),x))common++;
  printf("start=%zu best=%zu moves=%ld changed=%ld common-with-start=%d\n",start,best,it,changed,common);
}
