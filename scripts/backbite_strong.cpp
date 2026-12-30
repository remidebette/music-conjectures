// Two statements stronger than Kazazi's Conjecture 7.8 (arXiv:2610.05068, p. 9), tested on
// every small graph. See notes/problems/arxiv-2610.05068.md, "Two stronger statements".
// Enumeration, not proof.
//
// For each graph read (graph6, one per line, at most 16 vertices) that has a Hamiltonian path,
// the program decides
//   - whether backbites link all its Hamiltonian paths (a path and its reverse are one path);
//   - Dirac's condition (every degree at least n/2) and Ore's (the degrees of two
//     non-neighbours add up to at least n);
//   - whether its Bondy-Chvatal closure is complete (J. A. Bondy, V. Chvatal, "A method in
//     graph theory", Discrete Math. 15 (1976) 111-135: join two non-neighbours whose degrees
//     add up to at least n, until none is left);
//   - the crossing property: every Hamiltonian path w_1 ... w_n has an i with w_1 next to
//     w_(i+1) and w_n next to w_i (its ends are neighbours, or one backbite makes them so).
// It prints one line for each graph that has a complete closure or the crossing property and
// whose paths are not all linked, then the counts.
//
// Build:  g++ -O2 -std=c++17 -o out/backbite_strong scripts/backbite_strong.cpp
// Use:    geng -c -q 9 | out/backbite_strong            (nauty's geng; all connected graphs)
//         geng -C -d2 -q 10 3/64 | out/backbite_strong  (part 3 of 64 of the 10-vertex run)
// A graph with a complete closure, or with the crossing property and a Hamiltonian path, has
// a Hamiltonian cycle (three vertices or more), so -C -d2 (2-connected, degrees at least 2)
// loses none of them.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n; unsigned adj[16];
vector<u64> paths; bool propO, need, stop;
int cur[16];
inline u64 enc(const int*p){u64 c=0;for(int i=0;i<n;i++)c|=(u64)p[i]<<(4*i);return c;}
void dfs(int len,unsigned used){
  if(stop) return;
  if(len==n){ if(cur[0]<cur[n-1]){ paths.push_back(enc(cur));
      bool ok=false; for(int i=0;i+1<n&&!ok;i++) if((adj[cur[0]]>>cur[i+1]&1)&&(adj[cur[n-1]]>>cur[i]&1)) ok=true;
      if(!ok){ propO=false; if(!need) stop=true; } } return; }
  unsigned c=adj[cur[len-1]]&~used;
  while(c){int w=__builtin_ctz(c);c&=c-1;cur[len]=w;dfs(len+1,used|1u<<w);}
}
inline u64 canon(int*p){ if(p[0]>p[n-1]) reverse(p,p+n); return enc(p); }
int main(){
  string s; long total=0,hp=0,dir=0,ore=0,clo=0,po=0,dis=0,cloDis=0,poDis=0,oreDis=0,dirDis=0;
  while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; int bit=0,idx=1; 
    for(int i=0;i<n;i++)adj[i]=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((s[idx]-63)>>(5-bit))&1; if(++bit==6){bit=0;idx++;} if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    total++;
    int deg[16]; bool isDir=true,isOre=true; for(int i=0;i<n;i++){deg[i]=__builtin_popcount(adj[i]); if(2*deg[i]<n)isDir=false;}
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(!(adj[i]>>j&1)&&deg[i]+deg[j]<n) isOre=false;
    unsigned ca[16]; memcpy(ca,adj,sizeof ca); bool ch=true;
    while(ch){ch=false; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(!(ca[i]>>j&1)&&__builtin_popcount(ca[i])+__builtin_popcount(ca[j])>=n){ca[i]|=1u<<j;ca[j]|=1u<<i;ch=true;}}
    bool isClo=true; for(int i=0;i<n;i++) if(__builtin_popcount(ca[i])!=n-1) isClo=false;
    paths.clear(); propO=true; stop=false; need=isClo||isOre||isDir;
    for(int v=0;v<n;v++){cur[0]=v;dfs(1,1u<<v);}
    if(paths.empty())continue;
    hp++;
    dir+=isDir; ore+=isOre; clo+=isClo; po+=propO;
    if(!(isClo||propO||isOre||isDir)) continue;
    sort(paths.begin(),paths.end());
    vector<char> seen(paths.size(),0); vector<int> st; st.push_back(0); seen[0]=1; size_t cnt=1;
    int p[16],q[16];
    while(!st.empty()){ int x=st.back(); st.pop_back(); u64 c=paths[x]; for(int i=0;i<n;i++)p[i]=(c>>(4*i))&15;
      for(int side=0;side<2;side++){ // backbite at p[0]
        for(int k=2;k<n;k++) if(adj[p[0]]>>p[k]&1){ for(int i=0;i<k;i++)q[i]=p[k-1-i]; for(int i=k;i<n;i++)q[i]=p[i];
          u64 d=canon(q); int y=lower_bound(paths.begin(),paths.end(),d)-paths.begin(); if(!seen[y]){seen[y]=1;cnt++;st.push_back(y);} }
        reverse(p,p+n); } }
    bool conn=cnt==paths.size();
    if(!conn){ dis++; if(isDir)dirDis++; if(isOre)oreDis++;
      if(isClo){cloDis++; printf("CLOSURE-COUNTEREXAMPLE %s paths=%zu reached=%zu\n",s.c_str(),paths.size(),cnt);}
      if(propO){poDis++; printf("O-COUNTEREXAMPLE %s paths=%zu reached=%zu\n",s.c_str(),paths.size(),cnt);} }
  }
  printf("n=%d graphs=%ld withHP=%ld dirac=%ld ore=%ld closure=%ld propO=%ld | disconnected: dirac=%ld ore=%ld closure=%ld propO=%ld\n",n,total,hp,dir,ore,clo,po,dirDis,oreDis,cloDis,poDis);
}
