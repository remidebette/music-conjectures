// (Z/8)^k, Sidon sets in the sense of Babai and Sos: iterated greedy started from a given set.
// Each step removes up to MAXREMOVE random elements and refills in random order; a result of the
// same size is kept. Reports the best size, how often the set changed, and how much of the start is left.
// Usage: g++ -O2 -o restart scripts/sidon_babai_sos_restart.cpp
//        ./restart K FILE SECONDS SEED MAXREMOVE     FILE: words of K digits 0..7
#include <bits/stdc++.h>
using namespace std;
int m=8,k,n; vector<int> addt; static inline int add(int a,int b){return addt[(size_t)a*n+b];}
int main(int argc,char**argv){ k=atoi(argv[1]); double secs=atof(argv[3]); unsigned seed=atoi(argv[4]); int MR=atoi(argv[5]);
  n=1;for(int i=0;i<k;i++)n*=m; addt.assign((size_t)n*n,0);
  for(int a=0;a<n;a++)for(int b=0;b<n;b++){int x=a,y=b,r=0,p=1;for(int i=0;i<k;i++){r+=((x%m+y%m)%m)*p;p*=m;x/=m;y/=m;}addt[(size_t)a*n+b]=r;}
  mt19937 rng(seed); vector<int> S; vector<int> P(n,0),D(n,0); vector<char> in(n,0);
  auto can=[&](int x){int dx=add(x,x); if(P[dx])return false; for(int b:S){int s=add(x,b); if(P[s]||D[s])return false;} return true;};
  auto ins=[&](int x){for(int b:S)P[add(x,b)]++; D[add(x,x)]++; S.push_back(x);};
  auto del=[&](int i){int x=S[i];S[i]=S.back();S.pop_back();for(int b:S)P[add(x,b)]--;D[add(x,x)]--;};
  ifstream f(argv[2]); string w; while(f>>w){ if((int)w.size()!=k||!isdigit(w[0]))continue; int x=0,p=1; for(int i=0;i<k;i++){x+=(w[i]-'0')*p;p*=m;} if(in[x])continue; if(!can(x)){fprintf(stderr,"start set not Sidon at %s\n",w.c_str());return 1;} ins(x);in[x]=1; }
  fprintf(stderr,"start size %zu\n",S.size());
  vector<int> order(n);iota(order.begin(),order.end(),0);
  auto fill=[&](){shuffle(order.begin(),order.end(),rng);for(int x:order)if(!in[x]&&can(x)){ins(x);in[x]=1;}};
  size_t best=S.size(); auto t0=chrono::steady_clock::now(); long it=0, moved=0; vector<int> start=S;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    it++; vector<int> save=S; int r=1+rng()%MR;
    for(int j=0;j<r&&!S.empty();j++){int i=rng()%S.size();in[S[i]]=0;del(i);}
    fill();
    if(S.size()<save.size()){ while(!S.empty()){in[S.back()]=0;del(S.size()-1);} for(int x:save){ins(x);in[x]=1;} }
    else { vector<int> a=S,b=save; sort(a.begin(),a.end()); sort(b.begin(),b.end()); if(a!=b)moved++; }
    if(S.size()>best){best=S.size();fprintf(stderr,"%zu at it %ld:",best,it);for(int x:S){int y=x;fprintf(stderr," ");for(int i=0;i<k;i++){fprintf(stderr,"%d",y%m);y/=m;}}fprintf(stderr,"\n");}
  }
  int common=0; for(int x:start) if(in[x])common++;
  printf("k=%d best=%zu its=%ld changed-set moves=%ld, elements of the start still present=%d\n",k,best,it,moved,common);
}
