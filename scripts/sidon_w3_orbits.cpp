// (Z/8)^k as W_3(F_q), q=2^k, in the normal form (a,b,g) <-> (1+at)(1+bt^2)(1+gt^4) mod t^5 and mod {1+ct^3}.
// Search: unions of torus orbits {(a, c a^2, e a^4): a != 0}; largest number of orbits whose union is Sidon (Babai-Sos).
#include <bits/stdc++.h>
using namespace std;
int K,Q; vector<int> EXP,LOG;
int mul(int x,int y){ if(!x||!y) return 0; return EXP[(LOG[x]+LOG[y])%(Q-1)]; }
struct E{int a,b,g;};
static inline long long key(const E&x){ return ((long long)x.a*Q+x.b)*Q+x.g; }
E add(const E&x,const E&y){
  int e1=x.a^y.a; int aa=mul(x.a,y.a); int e2=aa^x.b^y.b; int e3=mul(e1,x.b^y.b);
  int e4=mul(x.b,y.b)^mul(aa,x.b^y.b)^x.g^y.g;
  return {e1,e2,e4^mul(e1,e3)^mul(mul(e1,e1),e2)};
}
int main(int argc,char**argv){
  K=atoi(argv[1]); Q=1<<K; int polys[]={0,0,7,11,19,37,67,137,285};
  EXP.assign(Q,0); LOG.assign(Q,0); int x=1; for(int i=0;i<Q-1;i++){EXP[i]=x;LOG[x]=i;x<<=1;if(x&Q)x^=polys[K];}
  // check order of (1,0,0)
  { E u={1,0,0},s=u; int o=1; while(s.a||s.b||s.g){s=add(s,u);o++;} fprintf(stderr,"order of (1,0,0) = %d\n",o);}
  int NO=Q*Q; // orbit index c*Q+e
  auto orbit=[&](int w){ vector<E> v; int c=w/Q,e=w%Q; for(int a=1;a<Q;a++){int a2=mul(a,a); v.push_back({a,mul(c,a2),mul(e,mul(a2,a2))});} return v;};
  auto sidon=[&](const vector<E>&S)->bool{
    unordered_set<long long> nd,db; nd.reserve(S.size()*S.size());
    for(auto&p:S) db.insert(key(add(p,p)));
    for(size_t i=0;i<S.size();i++)for(size_t j=i+1;j<S.size();j++){ long long k=key(add(S[i],S[j])); if(db.count(k)) return false; if(!nd.insert(k).second) return false; }
    return true; };
  // by symmetry (Frobenius etc) no reduction; first orbit arbitrary. Find compatible pairs with orbit w0 for each w0 in a sample
  vector<vector<E>> O(NO); for(int w=0;w<NO;w++) O[w]=orbit(w);
  int single=0; for(int w=0;w<NO;w++) if(sidon(O[w])) single++; printf("q=%d single orbits Sidon: %d of %d\n",Q,single,NO);
  // adjacency
  vector<vector<char>> adj(NO,vector<char>(NO,0)); long long edges=0;
  for(int w=0;w<NO;w++)for(int v=w+1;v<NO;v++){ vector<E> S=O[w]; S.insert(S.end(),O[v].begin(),O[v].end()); if(sidon(S)){adj[w][v]=adj[v][w]=1;edges++;} }
  printf("compatible pairs: %lld\n",edges);
  // greedy + DFS for cliques that are truly Sidon
  int best=0; vector<int> bestset; long long nodes=0; mt19937 rng(1);
  function<void(vector<int>&,vector<int>&)> dfs=[&](vector<int>&cur,vector<int>&cand){
    if((int)cur.size()>best){ best=cur.size(); bestset=cur; printf("orbits %d size %d:",best,best*(Q-1)); for(int w:cur) printf(" (%d,%d)",w/Q,w%Q); printf("\n"); fflush(stdout);}
    if(++nodes>atoll(argv[2])) return;
    for(size_t i=0;i<cand.size();i++){ int w=cand[i]; vector<E> S; for(int u:cur) S.insert(S.end(),O[u].begin(),O[u].end()); S.insert(S.end(),O[w].begin(),O[w].end()); if(!sidon(S)) continue;
      vector<int> nc; for(size_t j=i+1;j<cand.size();j++){ int v=cand[j]; bool ok=adj[w][v]; if(ok) nc.push_back(v);} cur.push_back(w); dfs(cur,nc); cur.pop_back(); if(nodes>atoll(argv[2])) return; }
  };
  vector<int> cur,cand; for(int w=0;w<NO;w++) cand.push_back(w); shuffle(cand.begin(),cand.end(),rng); dfs(cur,cand);
  printf("best orbits %d -> %d points; q=%d sqrt(n)=%.1f\n",best,best*(Q-1),Q,pow(Q,1.5));
}
