// Is there a walk that forgets? (notes/problems/arxiv-2610.05068.md, "The forced search").
// D is the cycle 0 1 ... n-1 and P a Hamiltonian path of k stretches of D. P is STUCK when no path
// linked to P along the edges of P and D has fewer than k stretches. A step from a stuck path:
// choose a path Q linked to P along the edges of P and D; Q must have a crossing, not chosen by
// us; add its two edges, move along the edges of P, D and these two, and stop at a path P' of k
// stretches (or fewer: won). The chords of P and of the crossing are then forgotten, only P' and
// D are kept. A stuck path has rank r if some Q sends every crossing to a path of rank < r (rank 0:
// not stuck). When every stuck path has a rank, the crossing statement holds for these n and k, with
// a quantity that decreases along the walk; a path without a rank says only that such a walk is
// not enough. Prints the number of stuck paths (up to the symmetries of D and reading direction)
// of each rank, then examples without a rank. Enumeration, not a formal proof.
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_walk scripts/backbite_walk.cpp
// Use:    out/backbite_walk 14 5 [threads] [list]     (n <= 25, number k of stretches)
#include <bits/stdc++.h>
#include <atomic>
#include <mutex>
#include <thread>
using namespace std;
typedef unsigned __int128 K;
struct H{ size_t operator()(K k)const{ unsigned long long a=k,b=k>>64; a=(a^(b*0x9E3779B97F4A7C15ull))*0xBF58476D1CE4E5B9ull; return a^(a>>31);} };
static int n,k;
static K raw(const int*p){ K r=0; for(int i=0;i<n;i++) r=r<<5|p[i]; return r; }
static K enc(const int*p){ if(p[0]<p[n-1]) return raw(p); int q[32]; for(int i=0;i<n;i++)q[i]=p[n-1-i]; return raw(q); }
static void dec(K x,int*p){ for(int i=n-1;i>=0;i--){p[i]=(int)x&31;x>>=5;} }
static bool inD(int a,int b){ int d=a>b?a-b:b-a; return d==1||d==n-1; }
static int parts(const int*p){ int c=1; for(int i=0;i+1<n;i++) c+=!inD(p[i],p[i+1]); return c; }
static K canon(const int*p){ K b=~(K)0; int q[32]; for(int e=0;e<2;e++){ int f=e?p[n-1]:p[0]; for(int s=0;s<2;s++){ for(int i=0;i<n;i++){ int x=(e?p[n-1-i]:p[i])-f; if(s)x=-x; q[i]=((x%n)+n)%n; } b=min(b,raw(q)); } } return b; }
// closure; stops early (returns true) at a path with fewer than k parts
static bool closure(const unsigned*adj,const int*start,vector<K>&out,unordered_set<K,H>&seen){
  out.clear(); seen.clear(); int p[32],q[32]; K e=enc(start); seen.insert(e); out.push_back(e);
  for(size_t h=0;h<out.size();h++){ dec(out[h],p); if(parts(p)<k) return true;
    for(int s=0;s<2;s++){ for(int j=2;j<n;j++) if(adj[p[0]]>>p[j]&1){ for(int i=0;i<j;i++)q[i]=p[j-1-i]; for(int i=j;i<n;i++)q[i]=p[i]; K d=enc(q); if(seen.insert(d).second) out.push_back(d);} reverse(p,p+n);} }
  return false; }
static void edges(const int*p,unsigned*adj){ for(int i=0;i<n;i++) adj[i]=(1u<<((i+1)%n))|(1u<<((i+n-1)%n)); for(int i=0;i+1<n;i++){adj[p[i]]|=1u<<p[i+1];adj[p[i+1]]|=1u<<p[i];} }
int main(int c,char**v){ n=atoi(v[1]); k=atoi(v[2]); int T=c>3?atoi(v[3]):8; bool lst=c>4;
  set<K> all; vector<int> len(k),pm(k);
  function<void(int,int)> rec=[&](int i,int left){ if(i==k-1){ len[i]=left; vector<int> st(k); for(int j=1;j<k;j++)st[j]=st[j-1]+len[j-1]; iota(pm.begin(),pm.end(),0);
      do for(unsigned r=0;r<(1u<<k);r++){ int p[32],m=0; for(int j:pm) for(int x=0;x<len[j];x++) p[m++]=(r>>j&1)?st[j]+len[j]-1-x:st[j]+x; if(parts(p)==k) all.insert(canon(p)); } while(next_permutation(pm.begin(),pm.end())); return; }
    for(int l=1;l<=left-(k-1-i);l++){len[i]=l;rec(i+1,left-l);} };
  rec(0,n);
  vector<K> S(all.begin(),all.end()),st; all.clear(); vector<char> stuck(S.size()); atomic<size_t> nx{0}; vector<thread> th;
  for(int t=0;t<T;t++) th.emplace_back([&]{ vector<K> o; unordered_set<K,H> se; unsigned a[32]; int p[32]; for(size_t i;(i=nx++)<S.size();){ dec(S[i],p); edges(p,a); stuck[i]=!closure(a,p,o,se);} }); for(auto&x:th)x.join(); th.clear();
  unordered_map<K,int,H> id; for(size_t i=0;i<S.size();i++) if(stuck[i]){ id[S[i]]=st.size(); st.push_back(S[i]); }
  printf("n=%d k=%d paths=%zu stuck=%zu",n,k,S.size(),st.size()); fflush(stdout);
  // G[i]: for each Q, for each crossing not won at once, the stuck paths reached
  vector<vector<vector<vector<int>>>> G(st.size()); vector<char> won(st.size()); nx=0;
  for(int t=0;t<T;t++) th.emplace_back([&]{ vector<K> o,o2; unordered_set<K,H> se; unsigned a[32],b[32]; int p[32],q[32],r[32]; for(size_t i;(i=nx++)<st.size();){ dec(st[i],p); edges(p,a); closure(a,p,o,se); auto qs=o;
      for(K x:qs){ dec(x,q); vector<vector<int>> cr; for(int j=0;j+1<n;j++){ memcpy(b,a,sizeof a); auto ad=[&](int y,int z){b[y]|=1u<<z;b[z]|=1u<<y;}; if(j) ad(q[0],q[j+1]); if(j+1<n-1) ad(q[n-1],q[j]);
            if(closure(b,q,o2,se)) continue; vector<int> to; bool w=false; for(K y:o2){ dec(y,r); if(parts(r)==k){ auto it=id.find(canon(r)); if(it==id.end()){w=true;break;} to.push_back(it->second);} } if(w) continue; sort(to.begin(),to.end()); to.erase(unique(to.begin(),to.end()),to.end()); cr.push_back(to); }
        if(cr.empty()){ won[i]=1; G[i].clear(); break; } G[i].push_back(cr); } } }); for(auto&x:th)x.join();
  vector<int> rk(st.size(),0); vector<long> h; for(int R=1;;R++){ vector<int> nw; for(size_t i=0;i<st.size();i++) if(!rk[i]){ bool ok=won[i]; for(auto&cr:G[i]){ if(ok)break; bool g=true; for(auto&to:cr){ bool f=false; for(int y:to) if(rk[y]){f=true;break;} if(!f){g=false;break;} } ok=g; } if(ok) nw.push_back(i);} if(nw.empty()) break; for(int i:nw) rk[i]=R; h.push_back(nw.size()); }
  long no=0; for(int x:rk) no+=!x; printf(" ranks:"); for(long x:h) printf(" %ld",x); printf(" norank=%ld\n",no);
  int sh=0; for(size_t i=0;i<st.size();i++) if((lst||sh<8)&&!rk[i]){ sh++; int p[32]; dec(st[i],p); for(int j=0;j<n;j++) printf("%s%d",j&&!inD(p[j-1],p[j])?" | ":" ",p[j]); puts(""); } }
