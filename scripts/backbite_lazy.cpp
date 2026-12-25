// Forced search on the crossing statement (notes/problems/arxiv-2610.05068.md, "The forced
// search"). Statement tested, for a given number n of vertices (n <= 25):
//   (L) let P be a Hamiltonian path and D a Hamiltonian cycle of a graph G, and let every path
//       linked to P by backbites have a crossing. Then P is linked to a path of D.
// By induction on the edges shared with D it is enough to IMPROVE. The two modes go together:
//   path   P is a path; an improvement is a linked path sharing more edges with D, or a linked
//          path with joined ends (a cycle) sharing at least as many;
//   cycle  P is a cycle; an improvement is a linked path sharing more edges with D than P minus
//          one of its own edges does.
// Neither mode alone gives (L): the first may stop at a cycle no better than P, which the second
// then takes up. For given n, (L) follows for k stretches from both modes for 2, ..., k.
//
// For each pair (P, D), P = 0 1 ... n-1 with k - 1 edges outside D, the program starts from the graph
// with the edges of P and D only and lists the paths linked to P. If one improves P the pair is
// done. If a path has no crossing, some crossing of it must be in G: the program takes the
// path with the fewest possible crossings and tries each in turn, adding its edges. If
// neither happens, G is a counterexample to (L), and it is printed (SATURATED). If all branches
// end by an improvement, (L) holds for every graph with such a pair. Exhaustive for the
// given n and k; enumeration, not a formal proof.
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_lazy scripts/backbite_lazy.cpp
// Use:    out/backbite_lazy 10 4 [threads] [cycle]   (n, number k of common stretches of P and D;
//           with "cycle", P is a cycle and only a path sharing more edges with D counts)
//         out/backbite_lazy 20 5 1 cycle 4,4,4,4,4 4,3,2,1 0,0,0,0   ("path" for a path; one pair:
//           lengths of the stretches, order in which D takes the others, 1 if taken backwards)
#include <bits/stdc++.h>
#include <atomic>
#include <mutex>
#include <thread>
using namespace std;
typedef unsigned __int128 u64; // 5 bits a vertex
struct H{ size_t operator()(u64 k)const{ unsigned long long a=k,b=k>>64; a=(a^(b*0x9E3779B97F4A7C15ull))*0xBF58476D1CE4E5B9ull; return a^(a>>31);} };
static int n, k; static bool cyc; static mutex mu; static atomic<long> pairsN{0}, open0{0}, nodes{0}, sat{0}; static atomic<int> maxd{0};
struct W {
  unsigned D[32]; int m; unordered_set<u64,H> seen;
  static u64 enc(const int*p){ u64 r=0; if(p[0]<p[n-1]) for(int i=0;i<n;i++) r|=(u64)p[i]<<(5*i); else for(int i=0;i<n;i++) r|=(u64)p[n-1-i]<<(5*i); return r; }
  // 1: improved; 0: every path has a crossing, no improvement; 2: branch on best
  int scan(const unsigned*adj,vector<pair<int,int>>*opt,int*ends){
    vector<u64> st; seen.clear(); int p[32],q[32]; for(int i=0;i<n;i++)p[i]=i; seen.insert(enc(p)); st.push_back(enc(p)); int best=1000; bool lack=false;
    while(!st.empty()){ u64 x=st.back(); st.pop_back(); for(int i=0;i<n;i++)p[i]=(x>>(5*i))&31;
      int c=0; for(int i=0;i+1<n;i++) c+=D[p[i]]>>p[i+1]&1; bool cl=adj[p[0]]>>p[n-1]&1; if(c>m||(!cyc&&cl&&c>=m)) return 1;
      unsigned a=adj[p[0]],b=adj[p[n-1]]; bool ok=false; for(int i=0;i+1<n&&!ok;i++) ok=(a>>p[i+1]&1)&&(b>>p[i]&1);
      if(!ok){ lack=true; vector<pair<int,int>> o; for(int i=1;i+2<n;i++){ int nc=c-(D[p[i]]>>p[i+1]&1)+(D[p[0]]>>p[i+1]&1)+(D[p[n-1]]>>p[i]&1); if(nc<m+(cyc?1:0)) o.push_back({p[i],p[i+1]}); }
        if((int)o.size()<best){best=o.size();*opt=o;ends[0]=p[0];ends[1]=p[n-1]; if(!best) return 1;} }
      for(int s=0;s<2;s++){ for(int j=2;j<n;j++) if(adj[p[0]]>>p[j]&1){ for(int i=0;i<j;i++)q[i]=p[j-1-i]; for(int i=j;i<n;i++)q[i]=p[i]; u64 d=enc(q); if(seen.insert(d).second) st.push_back(d);} reverse(p,p+n);} }
    return lack?2:0; }
  // false: saturated graph found
  bool solve(const unsigned*adj,int d){ nodes++; if(d>maxd) maxd=d; vector<pair<int,int>> o; int e[2]; int r=scan(adj,&o,e); if(r==1) return true;
    if(r==0){ sat++; lock_guard<mutex> l(mu); printf("SATURATED n=%d k=%d linked=%zu D:",n,k,seen.size()); int v=0,u=-1; do{ printf(" %d",v); int w=-1; for(int x=0;x<n;x++) if((D[v]>>x&1)&&x!=u){w=x;break;} u=v; v=w; }while(v!=0); printf(" extra:"); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((adj[i]>>j&1)&&j!=i+1&&!(D[i]>>j&1)) printf(" %d-%d",i,j); puts(""); fflush(stdout); return false; }
    int s=e[0],t=e[1]; bool res=true; for(auto[x,y]:o){ unsigned a2[32]; memcpy(a2,adj,sizeof a2); a2[s]|=1u<<y;a2[y]|=1u<<s;a2[t]|=1u<<x;a2[x]|=1u<<t; if(!solve(a2,d+1)) {res=false;break;} }
    return res; }
};
int main(int a,char**v){ n=atoi(v[1]); k=atoi(v[2]); int T=a>3?atoi(v[3]):8; cyc=a>4;
  vector<int> oneL, oneP, oneR; auto rd=[](const char*x){vector<int> r; stringstream q(x); string y; while(getline(q,y,',')) r.push_back(stoi(y)); return r;};
  if(a>7){ oneL=rd(v[5]); oneP=rd(v[6]); oneR=rd(v[7]); cyc=string(v[4])=="cycle"; }
  vector<vector<int>> cp; vector<int> cur; function<void(int,int)> rc=[&](int left,int parts){ if(parts==1){cur.push_back(left);cp.push_back(cur);cur.pop_back();return;} for(int x=1;x<=left-parts+1;x++){cur.push_back(x);rc(left-x,parts-1);cur.pop_back();} }; rc(n,k);
  vector<int> pm(k-1); iota(pm.begin(),pm.end(),1); vector<vector<int>> pms; do pms.push_back(pm); while(next_permutation(pm.begin(),pm.end()));
  if(!oneL.empty()){ cp={oneL}; pms={oneP}; }
  atomic<size_t> nx{0}; size_t J=cp.size()*pms.size(); vector<thread> th;
  for(int t=0;t<T;t++) th.emplace_back([&]{ W w; w.m=n-k; for(size_t j;(j=nx++)<J;){ auto&c=cp[j/pms.size()]; auto&pr=pms[j%pms.size()]; int st[33]; st[0]=0; for(int i=0;i<k;i++) st[i+1]=st[i]+c[i];
      for(unsigned r=0;r<(1u<<(k-1));r++){ // A_1 forward, then the others in order pr, reversed by r
        if(!oneR.empty()){ unsigned q=0; for(int i=0;i<k-1;i++) q|=(unsigned)oneR[i]<<i; if(q!=r) continue; }
        bool bad=false; for(int i=0;i<k-1;i++) if((r>>i&1)&&c[pr[i]]==1) bad=true; if(bad) continue;
        memset(w.D,0,sizeof w.D); unsigned P[32]={0}; for(int i=0;i+1<n;i++){P[i]|=1u<<(i+1);P[i+1]|=1u<<i;} if(cyc){P[0]|=1u<<(n-1);P[n-1]|=1u;}
        int last=st[1]-1; auto add=[&](int x,int y){ if(x==y||(w.D[x]>>y&1)||(P[x]>>y&1)) bad=true; w.D[x]|=1u<<y; w.D[y]|=1u<<x; };
        for(int i=0;i<k-1;i++){ int q=pr[i]; int f=st[q],l=st[q+1]-1; if(r>>i&1) swap(f,l); add(last,f); last=l; } add(last,0); if(bad) continue;
        for(int i=0;i<k;i++) for(int x=st[i];x+1<st[i+1];x++){ w.D[x]|=1u<<(x+1); w.D[x+1]|=1u<<x; }
        pairsN++; unsigned g[32]; for(int i=0;i<n;i++) g[i]=P[i]|w.D[i]; vector<pair<int,int>> o; int e[2]; if(w.scan(g,&o,e)==1) continue; open0++; w.solve(g,0); } } });
  for(auto&t:th)t.join();
  printf("n=%d k=%d pairs=%ld notAtOnce=%ld nodes=%ld depth=%d saturated=%ld\n",n,k,pairsN.load(),open0.load(),nodes.load(),maxd.load(),sat.load()); }
