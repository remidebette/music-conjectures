// The closure step for backbites (notes/problems/arxiv-2610.05068.md, "The closure step").
// G a graph on n vertices, u and v two non-adjacent vertices with deg u + deg v >= n
// (the pairs joined by the closure of J. A. Bondy and V. Chvatal, "A method in graph
// theory", Discrete Math. 15 (1976) 111-135). If backbites link all Hamiltonian paths of
// G + uv, do they link all those of G? Reads graph6 (at most 16 vertices); for every G whose
// Hamiltonian paths are not all linked, tries every such pair and prints the pairs where
// the step fails. With a second argument, only graphs G with a Hamiltonian cycle are tried.
//
//   g++ -O2 -std=c++17 -o out/backbite_closure_step scripts/backbite_closure_step.cpp
//   geng -c -q 8 | out/backbite_closure_step          every connected graph on 8 vertices
//   geng -C -d2 -q 10 | out/backbite_closure_step 0 ham   Hamiltonian graphs only
//
//   geng -C -d2 -q 10 | out/backbite_closure_step 0 ham list   also prints each Hamiltonian
//       graph whose paths are not linked, with the sizes of its groups of linked paths
//
// The first argument lowers the degree sum asked for (deg u + deg v >= n - slack).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n; unsigned adj[16]; vector<long> csz; vector<u64> paths; int cur[16];
inline u64 enc(const int*p){u64 c=0;for(int i=0;i<n;i++)c|=(u64)p[i]<<(4*i);return c;}
void dfs(int len,unsigned used){ if(len==n){ if(cur[0]<cur[n-1]) paths.push_back(enc(cur)); return; }
  unsigned c=adj[cur[len-1]]&~used; while(c){int w=__builtin_ctz(c);c&=c-1;cur[len]=w;dfs(len+1,used|1u<<w);} }
inline u64 canon(int*p){ if(p[0]>p[n-1]) reverse(p,p+n); return enc(p); }
int comps(){ paths.clear(); for(int v=0;v<n;v++){cur[0]=v;dfs(1,1u<<v);} csz.clear(); if(paths.empty())return 0;
  sort(paths.begin(),paths.end()); vector<char> seen(paths.size(),0); int nc=0; int p[16],q[16]; vector<int> st;
  for(size_t s0=0;s0<paths.size();s0++){ if(seen[s0])continue; nc++; csz.push_back(0); seen[s0]=1; st.push_back(s0);
    while(!st.empty()){ int x=st.back(); st.pop_back(); csz.back()++; u64 c=paths[x]; for(int i=0;i<n;i++)p[i]=(c>>(4*i))&15;
      for(int side=0;side<2;side++){ for(int k=2;k<n;k++) if(adj[p[0]]>>p[k]&1){ for(int i=0;i<k;i++)q[i]=p[k-1-i]; for(int i=k;i<n;i++)q[i]=p[i];
          u64 d=canon(q); int y=lower_bound(paths.begin(),paths.end(),d)-paths.begin(); if(!seen[y]){seen[y]=1;st.push_back(y);} }
        reverse(p,p+n); } } }
  return nc; }
int main(int argc,char**argv){ int slack=argc>1?atoi(argv[1]):0; string s; long tot=0,dis=0,pairs=0,fail=0,noHP=0,disHam=0; bool hamOnly=argc>2, list=argc>3;
  while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; int bit=0,idx=1; for(int i=0;i<n;i++)adj[i]=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((s[idx]-63)>>(5-bit))&1; if(++bit==6){bit=0;idx++;} if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    tot++; int c=comps(); if(c==1) continue; if(c==0){noHP++;continue;} dis++;
    { bool ham=false; int p[16]; for(u64 cc:paths){ for(int i=0;i<n;i++)p[i]=(cc>>(4*i))&15; if(adj[p[0]]>>p[n-1]&1){ham=true;break;} } if(ham){ disHam++; if(list){ int e=0; for(int i=0;i<n;i++)e+=__builtin_popcount(adj[i]); sort(csz.begin(),csz.end());
        printf("HAMILTONIAN-NOT-LINKED %s edges=%d groups=%d sizes=",s.c_str(),e/2,c); for(long z:csz)printf("%ld,",z); printf("\n"); } } else if(hamOnly) continue; }
    for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!(adj[u]>>v&1)&&__builtin_popcount(adj[u])+__builtin_popcount(adj[v])>=n-slack){
      pairs++; adj[u]|=1u<<v;adj[v]|=1u<<u; int c2=comps(); adj[u]&=~(1u<<v);adj[v]&=~(1u<<u);
      if(c2==1){ fail++; printf("STEP-FAILS %s u=%d v=%d compsG=%d\n",s.c_str(),u,v,c); } } }
  printf("n=%d graphs=%ld notLinked=%ld notLinkedHam=%ld noHamPath=%ld pairsTried=%ld stepFails=%ld\n",n,tot,dis,disHam,noHP,pairs,fail); }
