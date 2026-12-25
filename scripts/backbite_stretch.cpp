// One stretch in common to a Hamiltonian path P and the cycle D = 0,1,...,n-1: can it always grow?
// (notes/problems/arxiv-2610.05068.md, statement (E)). Random samples, not a proof.
// P is made of k stretches of D, shuffled and turned at random; one of them, A, is chosen at random. The
// graph starts with the edges of P and D. Goal: a linked path that contains A and the next edge of D, at
// either end of A, or at one end given in advance. If the goal is out of reach, a linked path without a
// crossing is chosen, every crossing it could have is tried, and its two edges are added. "depthd": d
// crossings in a row are enough; "more": the limit is not; "unknown": a list was cut short.
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_stretch scripts/backbite_stretch.cpp
// Use:    out/backbite_stretch n k either|given samples-per-thread threads max-crossings
#include <bits/stdc++.h>
#include <atomic>
#include <mutex>
#include <thread>
using namespace std; typedef string S; typedef uint64_t U;
static int n,k; static bool J; static bool inD(int a,int b){int d=abs(a-b);return d==1||d==n-1;}
static pair<int,int> f(const S&p){int c=1,m=1,l=1;for(int i=0;i+1<n;i++)if(inD(p[i],p[i+1])){l++;m=max(m,l);}else{c++;l=1;}return{c,m};}
static thread_local U Ga,Gb; static thread_local int gm; // goal: edge masks x->x+1 for A plus an extra edge; Ga (left) or Gb (right)
static U emask(const S&p){U e=0;for(int i=0;i+1<n;i++){int a=p[i],b=p[i+1]; if((a+1)%n==b)e|=1ull<<a; else if((b+1)%n==a)e|=1ull<<b;}return e;}
static S nf(const S&p){ if(p[0]<p[n-1])return p; return S(p.rbegin(),p.rend()); }
static int clo(const U*adj,const S&s,int K,int M,vector<S>&o){ unordered_set<S> se; o.clear(); S e=nf(s); se.insert(e); o.push_back(e); for(size_t h=0;h<o.size();h++){ S p=o[h]; U e=emask(p); if((e&Gb)==Gb||(gm&&(e&Ga)==Ga)) return 1; if(o.size()>60000) return 2; for(int r=0;r<2;r++){ for(int j=2;j<n;j++) if(adj[(int)p[0]]>>p[j]&1){ S q=p; reverse(q.begin(),q.begin()+j); q=nf(q); if(se.insert(q).second)o.push_back(q);} reverse(p.begin(),p.end()); } } return 0; }
// 1 yes, 0 no, 2 unknown
static int solve(const U*a,const S&p,int K,int M,int d){ vector<S> o; int w=clo(a,p,K,M,o); if(w)return w; if(!d) return 0; bool un=false; vector<pair<int,int>> ord; for(size_t i=0;i<o.size();i++)ord.push_back({f(o[i]).first,(int)i}); sort(ord.begin(),ord.end()); int cand=0;
  for(auto[c,i]:ord){ const S&q=o[i]; U s=a[(int)q[0]],t=a[(int)q[n-1]]; if(s>>q[n-1]&1)continue; bool has=false; for(int j=0;j+1<n&&!has;j++)has=(s>>q[j+1]&1)&&(t>>q[j]&1); if(has)continue; if(++cand>40){un=true;break;} int ok=1; for(int j=0;j+1<n&&ok==1;j++){ U b[64]; memcpy(b,a,sizeof b); auto ad=[&](int x,int y){if(x!=y){b[x]|=1ull<<y;b[y]|=1ull<<x;}}; ad(q[0],q[j+1]);ad(q[n-1],q[j]); ok=solve(b,q,K,M,d-1);} if(ok==1)return 1; if(ok==2)un=true; }
  return cand==0?3:un?2:0; } // 3: every path has a crossing already: a counterexample to the goal
int main(int c,char**v){ n=atoi(v[1]);k=atoi(v[2]);J=v[3][0]=='g';long N=atol(v[4]);int T=atoi(v[5]),D=atoi(v[6]); map<string,long> H; mutex mu; vector<thread> th; atomic<int> sh{0};
  for(int t=0;t<T;t++)th.emplace_back([&,t]{ mt19937 R(77+t); vector<S> o; for(long it=0;it<N;){ set<int> cs; while((int)cs.size()<k-1) cs.insert(1+R()%(n-1)); vector<int> b(cs.begin(),cs.end()); b.insert(b.begin(),0); b.push_back(n); vector<int> pm(k); iota(pm.begin(),pm.end(),0); shuffle(pm.begin(),pm.end(),R); S p; for(int j:pm){ S q; for(int x=b[j];x<b[j+1];x++)q+=char(x); if(R()&1)reverse(q.begin(),q.end()); p+=q; } auto[K,M]=f(p); if(K!=k||k==1) continue; it++;
      { int j=R()%k; U m=0; for(int x=b[j];x+1<b[j+1];x++)m|=1ull<<x; gm=!J; int l=(b[j]+n-1)%n,r=b[j+1]-1; if(J&&(R()&1)){Gb=m|1ull<<l;}else Gb=m|1ull<<r; Ga=m|1ull<<l; }
      U a[64]={0}; auto ad=[&](int x,int y){a[x]|=1ull<<y;a[y]|=1ull<<x;}; for(int x=0;x<n;x++)ad(x,(x+1)%n); for(int x=0;x+1<n;x++)ad(p[x],p[x+1]);
      int d=0,r=0; for(;d<=D;d++){ r=solve(a,p,K,M,d); if(r)break; } string key=r==1?"depth"+to_string(d):r==0?"more":r==2?"unknown"+to_string(d):"COUNTEREXAMPLE"; lock_guard<mutex> g(mu); H[key]++; if((r==3||r==0)&&sh++<3){ printf("%s:",key.c_str()); for(int i=0;i<n;i++)printf("%s%d",i&&!inD(p[i-1],p[i])?" | ":" ",p[i]); puts(""); } } });
  for(auto&x:th)x.join(); printf("n=%d k=%d %s:",n,k,J?"one given side":"either side"); for(auto&[a,b]:H)printf(" %s=%ld",a.c_str(),b); puts(""); }
