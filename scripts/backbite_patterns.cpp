// Loops that backbites cannot bring much closer to a given loop, without any crossing assumed
// (notes/problems/arxiv-2610.05068.md, "The forced search"). X and D are two Hamiltonian cycles of
// the graph X + D; X is cut by the edges not in D into K arcs, all of L vertices, and D takes the
// arcs in another order, some of them backwards. The program lists, for every such pattern, the
// paths linked to X in X + D, and prints the patterns where none shares with D at least G edges
// more than X minus one of its own edges does. Enumeration, not proof.
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_patterns scripts/backbite_patterns.cpp
// Use:    out/backbite_patterns 5 4 2 [threads]     (K, L, G; K * L <= 25)
//         prints the order in which D takes the arcs, a minus sign for "backwards".
#include <bits/stdc++.h>
#include <atomic>
#include <mutex>
#include <thread>
using namespace std;
typedef unsigned __int128 u;
struct H{ size_t operator()(u k)const{ unsigned long long a=k,b=k>>64; a=(a^(b*0x9E3779B97F4A7C15ull))*0xBF58476D1CE4E5B9ull; return a^(a>>31);} };
int main(int c,char**v){ int K=atoi(v[1]),L=atoi(v[2]),G=atoi(v[3]),T=c>4?atoi(v[4]):8,n=K*L; mutex mu; map<int,long> hist; atomic<long> tot{0};
  vector<vector<int>> ps; vector<int> p(K-1); iota(p.begin(),p.end(),1); do ps.push_back(p); while(next_permutation(p.begin(),p.end()));
  atomic<size_t> nx{0}; vector<thread> th; for(int t=0;t<T;t++) th.emplace_back([&]{ unordered_set<u,H> seen; vector<u> st;
    for(size_t j;(j=nx++)<ps.size();) for(unsigned r=0;r<(1u<<(K-1));r++){ unsigned D[32]={0},A[32]={0}; for(int i=0;i<n;i++){int w=(i+1)%n;A[i]|=1u<<w;A[w]|=1u<<i;} bool bad=false;
      for(int i=0;i<n;i++) if(i%L!=L-1){D[i]|=1u<<(i+1);D[i+1]|=1u<<i;} int last=L-1; auto add=[&](int x,int y){ if(A[x]>>y&1) bad=true; D[x]|=1u<<y;D[y]|=1u<<x; };
      for(int i=0;i<K-1;i++){ int q=ps[j][i],f=q*L,l=f+L-1; if(r>>i&1) swap(f,l); add(last,f); last=l; } add(last,0); if(bad) continue; tot++;
      for(int i=0;i<n;i++) A[i]|=D[i];
      auto enc=[&](const int*q){ u e=0; if(q[0]<q[n-1]) for(int i=n-1;i>=0;i--) e=e<<5|q[i]; else for(int i=0;i<n;i++) e=e<<5|q[i]; return e; };
      seen.clear(); st.clear(); int a[32],b[32],best=-99; for(int i=0;i<n;i++)a[i]=i; seen.insert(enc(a)); st.push_back(enc(a));
      while(!st.empty()&&best<G){ u x=st.back(); st.pop_back(); for(int i=0;i<n;i++)a[i]=(int)(x>>(5*i))&31; int s=0; for(int i=0;i+1<n;i++) s+=D[a[i]]>>a[i+1]&1; best=max(best,s-(n-K));
        for(int z=0;z<2;z++){ for(int k=2;k<n;k++) if(A[a[0]]>>a[k]&1){ for(int i=0;i<k;i++)b[i]=a[k-1-i]; for(int i=k;i<n;i++)b[i]=a[i]; u e=enc(b); if(seen.insert(e).second) st.push_back(e);} reverse(a,a+n);} }
      if(best<G){ lock_guard<mutex> l(mu); hist[best]++; printf("best %d: 1",best); for(int i=0;i<K-1;i++) printf(" %d",(r>>i&1)?-(ps[j][i]+1):ps[j][i]+1); puts(""); } } });
  for(auto&t:th)t.join(); printf("K=%d L=%d patterns=%ld",K,L,tot.load()); for(auto[g,h]:hist) printf(" best%d=%ld",g,h); puts(""); }
