// The crossing statement on sparse graphs (notes/problems/arxiv-2610.05068.md): every graph made
// of an n-cycle and c chords (n <= 16). A graph with a Hamiltonian path and the crossing property
// has a Hamiltonian cycle, so for given n this meets every such graph with n + c edges, some of
// them several times: only the chord sets holding the chord {0, L}, L the shortest chord length
// of the set, are read, which removes most of the repeats by the symmetries of the cycle.
//
// For each graph: walk through the backbites from the cycle, stopping at the first path with no
// crossing; if none is met, list all Hamiltonian paths, test each for a crossing, and compare
// their number with the number reached. Prints each graph with the crossing property whose paths
// are not all linked (COUNTEREXAMPLE), then the counts. Enumeration, not proof.
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_chords scripts/backbite_chords.cpp
// Use:    out/backbite_chords 12 4 [threads] [list]
//         (vertices, chords; "list" also prints every graph with the crossing property)
#include <bits/stdc++.h>
#include <atomic>
#include <mutex>
#include <thread>
using namespace std;
typedef unsigned long long u64;
static int n, c; static vector<pair<int,int>> ch; static bool lst;
static atomic<long> total{0}, withO{0}, bad{0}, localO{0}; static mutex mu;
struct W {
  unsigned adj[16]; vector<u64> st; unordered_set<u64> seen; long cnt; bool ok; int cur[16];
  u64 enc(const int*p){ u64 r=0; if(p[0]<p[n-1]) for(int i=0;i<n;i++) r|=(u64)p[i]<<(4*i); else for(int i=0;i<n;i++) r|=(u64)p[n-1-i]<<(4*i); return r; }
  bool cross(const int*p){ unsigned a=adj[p[0]], b=adj[p[n-1]]; for(int i=0;i+1<n;i++) if((a>>p[i+1]&1)&&(b>>p[i]&1)) return true; return false; }
  bool local(){ seen.clear(); st.clear(); int p[16],q[16]; for(int i=0;i<n;i++)p[i]=i; u64 e=enc(p); seen.insert(e); st.push_back(e);
    while(!st.empty()){ u64 x=st.back(); st.pop_back(); for(int i=0;i<n;i++)p[i]=(x>>(4*i))&15; if(!cross(p)) return false;
      for(int s=0;s<2;s++){ for(int k=2;k<n;k++) if(adj[p[0]]>>p[k]&1){ for(int i=0;i<k;i++)q[i]=p[k-1-i]; for(int i=k;i<n;i++)q[i]=p[i];
          u64 d=enc(q); if(seen.insert(d).second) st.push_back(d); } reverse(p,p+n); } }
    return true; }
  void dfs(int len,unsigned used){ if(!ok) return; if(len==n){ if(cur[0]<cur[n-1]){ cnt++; if(!cross(cur)) ok=false; } return; }
    unsigned m=adj[cur[len-1]]&~used; while(m){int w=__builtin_ctz(m);m&=m-1;cur[len]=w;dfs(len+1,used|1u<<w);} }
  void test(const vector<int>&s){ for(int i=0;i<n;i++)adj[i]=(1u<<((i+1)%n))|(1u<<((i+n-1)%n)); for(int x:s){auto[a,b]=ch[x];adj[a]|=1u<<b;adj[b]|=1u<<a;}
    total++; if(!local()) return; localO++; cnt=0; ok=true; for(int v=0;v<n&&ok;v++){cur[0]=v;dfs(1,1u<<v);}
    bool sep=ok&&cnt!=(long)seen.size(); if(ok) withO++; if(sep) bad++;
    if(sep||(ok&&lst)){ lock_guard<mutex> g(mu); printf("%s n=%d paths=%ld reached=%zu chords",sep?"COUNTEREXAMPLE":"crossing",n,cnt,seen.size()); for(int x:s)printf(" %d-%d",ch[x].first,ch[x].second); puts(""); fflush(stdout);} }
};
int main(int a,char**v){ n=atoi(v[1]); c=atoi(v[2]); int T=a>3?atoi(v[3]):4; lst=a>4;
  vector<int> len; for(int i=0;i<n;i++)for(int j=i+2;j<n;j++){ int d=min(j-i,n-j+i); if(d>=2){ch.push_back({i,j});} }
  // jobs: (index of {0,L}, second chosen chord)
  struct J{int f,s;}; vector<J> jobs; auto L=[&](int x){int d=ch[x].second-ch[x].first;return min(d,n-d);};
  for(int f=0;f<(int)ch.size();f++) if(ch[f].first==0&&ch[f].second<=n/2){ if(c==1){jobs.push_back({f,-1});continue;} for(int s=0;s<(int)ch.size();s++) if(s!=f&&L(s)>=L(f)) jobs.push_back({f,s}); }
  atomic<size_t> nx{0}; vector<thread> th; for(int t=0;t<T;t++) th.emplace_back([&]{ W w; for(size_t j;(j=nx++)<jobs.size();){ auto[f,s]=jobs[j]; vector<int> cs{f}; if(s>=0)cs.push_back(s);
      function<void(int)> rec=[&](int from){ if((int)cs.size()==c){w.test(cs);return;} for(int x=from;x<(int)ch.size();x++) if(x!=f&&L(x)>=L(f)){cs.push_back(x);rec(x+1);cs.pop_back();} };
      rec(s+1); } });
  for(auto&t:th)t.join();
  printf("n=%d chords=%d graphs=%ld componentCrossing=%ld crossing=%ld notLinked=%ld\n",n,c,total.load(),localO.load(),withO.load(),bad.load()); }
