// Random graphs with as few edges as the crossing property allows, as test cases for
// scripts/backbite_strong.cpp (notes/problems/arxiv-2610.05068.md, "Past 10 vertices").
// Start from the complete graph and take the edges away in a random order; an edge is put
// back when the graph without it has a Hamiltonian path with no crossing (or no Hamiltonian
// path). What is left loses the property with any further edge. Prints graph6, one per line.
//
// Build:  g++ -O2 -std=c++17 -o out/backbite_crossing_minimal scripts/backbite_crossing_minimal.cpp
// Use:    out/backbite_crossing_minimal 11 2000 5 | out/backbite_strong   (vertices, samples, seed)
// About 1 s a sample for 11 vertices, 20 s for 12, some minutes for 13.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; int cur[16]; bool bad; long found;
void dfs(int len,unsigned used){
  if(bad) return;
  if(len==n){ found++; bool ok=false; for(int i=0;i+1<n&&!ok;i++) if((adj[cur[0]]>>cur[i+1]&1)&&(adj[cur[n-1]]>>cur[i]&1)) ok=true; if(!ok) bad=true; return; }
  unsigned c=adj[cur[len-1]]&~used;
  while(c&&!bad){int w=__builtin_ctz(c);c&=c-1;cur[len]=w;dfs(len+1,used|1u<<w);}
}
bool propO(){ bad=false; found=0; for(int v=0;v<n&&!bad;v++){cur[0]=v;dfs(1,1u<<v);} return !bad&&found>0; }
int main(int argc,char**argv){ n=atoi(argv[1]); int cnt=atoi(argv[2]); mt19937 rng(atoi(argv[3]));
  for(int t=0;t<cnt;t++){ for(int i=0;i<n;i++)adj[i]=((1u<<n)-1)&~(1u<<i);
    vector<pair<int,int>> e; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)e.push_back({i,j}); shuffle(e.begin(),e.end(),rng);
    for(auto [i,j]:e){ adj[i]&=~(1u<<j); adj[j]&=~(1u<<i); if(!propO()){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    string s(1,char(63+n)); int bit=0,v=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ v=v*2+((adj[i]>>j)&1); if(++bit==6){s+=char(63+v);bit=0;v=0;} }
    if(bit){ v<<=(6-bit); s+=char(63+v);} puts(s.c_str()); fflush(stdout); }
}
