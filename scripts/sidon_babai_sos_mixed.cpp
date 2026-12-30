// Sidon sets in the sense of Babai and Sos in a product of cyclic groups Z/m_1 x ... x Z/m_k
// (a + b = c + d forces equal pairs up to order, or a = b and c = d; 2a = 2c is allowed).
// Iterated greedy: remove a few random elements, refill in random order, keep if not smaller.
// Usage: g++ -O2 -o mix scripts/sidon_babai_sos_mixed.cpp
//        ./mix MODULI SECONDS SEED      one digit per factor, e.g. ./mix 444222 60 1
#include <bits/stdc++.h>
using namespace std;
int m,k,n; vector<int> addt; // flat add table for small n
static inline int add(int a,int b){return addt[a*n+b];}
int main(int argc,char**argv){
  string M=argv[1];k=M.size();double secs=atof(argv[2]);unsigned seed=atoi(argv[3]);bool strict=false;
  n=1;for(int i=0;i<k;i++)n*=(M[i]-48); addt.assign((size_t)n*n,0);
  for(int a=0;a<n;a++)for(int b=0;b<n;b++){int x=a,y=b,r=0,p=1;for(int i=0;i<k;i++){int mm=M[i]-48;r+=((x%mm+y%mm)%mm)*p;p*=mm;x/=mm;y/=mm;}addt[a*n+b]=r;}
  mt19937 rng(seed); vector<int> S; vector<int> P(n,0),D(n,0); // counts of pair sums and doubles
  auto can=[&](int x){ // S does not contain x
    int dx=add(x,x); if(P[dx])return false; if(strict&&D[dx])return false;
    for(int b:S){int s=add(x,b); if(P[s]||D[s])return false;} return true;};
  auto ins=[&](int x){for(int b:S)P[add(x,b)]++; D[add(x,x)]++; S.push_back(x);};
  auto del=[&](int i){int x=S[i];S[i]=S.back();S.pop_back();for(int b:S)P[add(x,b)]--;D[add(x,x)]--;};
  vector<int> order(n);iota(order.begin(),order.end(),0); vector<char> in(n,0);
  auto fill=[&](){shuffle(order.begin(),order.end(),rng);for(int x:order)if(!in[x]&&can(x)){ins(x);in[x]=1;}};
  fill(); vector<int> best=S; auto t0=chrono::steady_clock::now(); long it=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    it++; vector<int> save=S; int r=1+rng()%4;
    for(int j=0;j<r&&!S.empty();j++){int i=rng()%S.size();in[S[i]]=0;del(i);}
    fill();
    if(S.size()<save.size()){ // revert
      while(!S.empty()){in[S.back()]=0;del(S.size()-1);} for(int x:save){ins(x);in[x]=1;} }
    if(S.size()>best.size()){best=S;fprintf(stderr,"%zu at it %ld:",best.size(),it);for(int x:best){int y=x;for(int i=0;i<k;i++){int mm=M[i]-48;fprintf(stderr,"%d",y%mm);y/=mm;}fprintf(stderr," ");}fprintf(stderr,"\n");}
  }
  printf("%s n=%d best=%zu its=%ld\n",M.c_str(),n,best.size(),it);
  for(int x:best){int y=x;for(int i=0;i<k;i++){int mm=M[i]-48;printf("%d",y%mm);y/=mm;}printf(" ");}printf("\n");
}
