// The crossing statement on larger sparse graphs (notes/problems/arxiv-2610.05068.md): a cycle with
// c chords, given by the way the 2c chord ends are paired round the cycle and by the number of
// cycle edges (the gap) between one chord end and the next, taken from a given list (0: two
// chords share an end; 3: two vertices of degree 2 between). Up to 25 vertices.
//
// For each graph (simple ones only) it walks through the backbites from the cycle and stops at
// the first path with no crossing. If there is none, it lists all Hamiltonian paths and prints
//   LOCAL-CYCLE     some Hamiltonian cycle is not reached (every path reached has a crossing);
//   COUNTEREXAMPLE  every Hamiltonian path has a crossing and some are not reached.
// The gap sequences are taken up to rotation and reflection; a graph may still come several
// times. Enumeration, not proof.
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_gaps scripts/backbite_gaps.cpp
// Use:    out/backbite_gaps 5 0,1,2,3 [threads]        (chords, gaps allowed)
#include <bits/stdc++.h>
#include <atomic>
#include <mutex>
#include <thread>
using namespace std;
typedef unsigned __int128 K;
struct H{ size_t operator()(K k)const{ unsigned long long a=k, b=k>>64; a=(a^(b*0x9E3779B97F4A7C15ull))*0xBF58476D1CE4E5B9ull; return a^(a>>31);} };
static atomic<long> total{0}, loc{0}, locO{0}, locCyc{0}, bad{0}, unreached{0}; static mutex mu;
struct W {
  int n; unsigned adj[32]; vector<K> st; unordered_set<K,H> seen; int cur[32]; long cnt,cyc; bool all;
  K enc(const int*p){ K r=0; if(p[0]<p[n-1]) for(int i=n-1;i>=0;i--) r=r<<5|p[i]; else for(int i=0;i<n;i++) r=r<<5|p[i]; return r; }
  bool cross(const int*p){ unsigned a=adj[p[0]], b=adj[p[n-1]]; for(int i=0;i+1<n;i++) if((a>>p[i+1]&1)&&(b>>p[i]&1)) return true; return false; }
  bool local(){ seen.clear(); st.clear(); int p[32],q[32]; for(int i=0;i<n;i++)p[i]=i; K e=enc(p); seen.insert(e); st.push_back(e);
    while(!st.empty()){ K x=st.back(); st.pop_back(); for(int i=0;i<n;i++)p[i]=(int)(x>>(5*i))&31; if(!cross(p)) return false;
      for(int s=0;s<2;s++){ for(int k=2;k<n;k++) if(adj[p[0]]>>p[k]&1){ for(int i=0;i<k;i++)q[i]=p[k-1-i]; for(int i=k;i<n;i++)q[i]=p[i];
          K d=enc(q); if(seen.insert(d).second) st.push_back(d); } reverse(p,p+n); } }
    return true; }
  void dfs(int len,unsigned used){ if(len==n){ if(cur[0]<cur[n-1]&&!seen.count(enc(cur))){ cnt++; if(adj[cur[0]]>>cur[n-1]&1) cyc++; if(!cross(cur)) all=false; } return; }
    unsigned m=adj[cur[len-1]]&~used; while(m){int w=__builtin_ctz(m);m&=m-1;cur[len]=w;dfs(len+1,used|1u<<w);} }
};
int main(int a,char**v){ int c=atoi(v[1]), T=a>3?atoi(v[3]):8, m=2*c; vector<int> gs; { stringstream s(v[2]); string x; while(getline(s,x,',')) gs.push_back(stoi(x)); }
  vector<vector<int>> nk; vector<int> g(m); // gap necklaces
  function<void(int)> rec=[&](int i){ if(i==m){ for(int r=0;r<m;r++) for(int d=0;d<2;d++){ for(int j=0;j<m;j++){ int x=d?g[((r-j)%m+m)%m]:g[(r+j)%m]; if(x<g[j]) return; if(x>g[j]) break; } }
      int n=accumulate(g.begin(),g.end(),0); if(n<=25&&n>=4) nk.push_back(g); return; } for(int x:gs){ if(x<g[0]&&i) continue; g[i]=x; rec(i+1);} };
  rec(0);
  vector<vector<pair<int,int>>> mt; vector<pair<int,int>> cu; function<void(unsigned)> rm=[&](unsigned u){ int i=0; while(i<m&&(u>>i&1))i++; if(i==m){mt.push_back(cu);return;} for(int j=i+1;j<m;j++) if(!(u>>j&1)){cu.push_back({i,j});rm(u|1u<<i|1u<<j);cu.pop_back();} }; rm(0);
  fprintf(stderr,"%zu gap sequences, %zu pairings\n",nk.size(),mt.size());
  atomic<size_t> nx{0}; vector<thread> th; for(int t=0;t<T;t++) th.emplace_back([&]{ W w; for(size_t i;(i=nx++)<nk.size();){ auto&g=nk[i]; int pos[32],n=0; for(int j=0;j<m;j++){pos[j]=n;n+=g[j];} w.n=n;
      for(int j=0;j<m;j++) pos[j]%=n;
      for(auto&M:mt){ for(int x=0;x<n;x++) w.adj[x]=(1u<<((x+1)%n))|(1u<<((x+n-1)%n)); bool ok=true; for(auto[p,q]:M){ int x=pos[p],y=pos[q]; if(x==y||(w.adj[x]>>y&1)){ok=false;break;} w.adj[x]|=1u<<y; w.adj[y]|=1u<<x; } if(!ok) continue;
        total++; if(!w.local()) continue; loc++; w.cnt=w.cyc=0; w.all=true; for(int x=0;x<n;x++){w.cur[0]=x;w.dfs(1,1u<<x);}
        if(w.all) locO++; if(w.cnt) unreached++; if(w.cyc||(w.all&&w.cnt)){ if(w.cyc)locCyc++; if(w.all)bad++; lock_guard<mutex> l(mu); printf("%s n=%d reached=%zu others=%ld closed=%ld chords",w.all?"COUNTEREXAMPLE":"LOCAL-CYCLE",n,w.seen.size(),w.cnt,w.cyc); for(auto[p,q]:M)printf(" %d-%d",pos[p],pos[q]); puts(""); fflush(stdout);} } } });
  for(auto&t:th)t.join();
  printf("chords=%d gaps=%s graphs=%ld componentCrossing=%ld withOthers=%ld crossing=%ld localCycle=%ld notLinked=%ld\n",c,v[2],total.load(),loc.load(),unreached.load(),locO.load(),locCyc.load(),bad.load()); }
