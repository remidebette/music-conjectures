// Three tests of Babai-Sos Sidon sets of (Z/8)^K made of blocks that are not orbits of one group.
// R = (Z/8)[x]/(f), T* = the Teichmuller units, elements as integers with 3 bits per digit (printed in octal).
//
//   orbits K M        unions of T* and of translated orbits u T* + x, by a complete search: the number of
//                     blocks that fit with T*, of unions of 2, 3, ... blocks, up to M blocks, then single elements
//   cosets K 0 D SEED RUNS      random greedy sets made of translated cosets u C + x, C the subgroup of order D of T*
//   digits K 0 M SEED ITERS TRIALS   remove-and-refill search inside T + 2 A + 4 G, A a random set of M
//                     elements of T (T = T* and 0)
//
// Build: g++ -O2 -o sidon_translated_orbits scripts/sidon_translated_orbits.cpp
#include <bits/stdc++.h>
using namespace std;
int K,N,Q; int POLY[11]={0,0,0,0b1011,0b10011,0b100101,0b1000011};
int addv(int a,int b){int r=0;for(int i=0;i<K;i++){r|=((((a>>(3*i))&7)+((b>>(3*i))&7))&7)<<(3*i);}return r;}
int mulv(int a,int b){int r[32]={0};for(int i=0;i<K;i++)for(int j=0;j<K;j++)r[i+j]+=((a>>(3*i))&7)*((b>>(3*j))&7);
 for(int d=2*K-2;d>=K;d--){int c=r[d]&7;if(c)for(int i=0;i<K;i++)if((POLY[K]>>i)&1)r[d-K+i]-=c;r[d]=0;}
 int o=0;for(int i=0;i<K;i++)o|=(r[i]&7)<<(3*i);return o;}
vector<int> stampP,stampD;int cur=0;
bool sidon(const vector<int>&S){cur++;for(int a:S){stampD[addv(a,a)]=cur;}
 for(size_t i=0;i<S.size();i++)for(size_t j=i+1;j<S.size();j++){int s=addv(S[i],S[j]);if(stampP[s]==cur||stampD[s]==cur)return false;stampP[s]=cur;}return true;}
int main(int argc,char**argv){string mode=argv[1];argv++;K=atoi(argv[1]);int M=atoi(argv[2]);N=1<<(3*K);Q=(1<<K)-1;stampP.assign(N,0);stampD.assign(N,0);
 int t=8;for(int i=0;i<2*K;i++)t=mulv(t,t);vector<int>T;int p=1;for(int i=0;i<Q;i++){T.push_back(p);p=mulv(p,t);}
 set<int> ts(T.begin(),T.end()); if((int)ts.size()!=Q){puts("bad T");return 1;}
 if(mode=="orbits"){
 // orbit reps u
 vector<char> seen(N,0);vector<vector<int>> orb;for(int u=1;u<N;u++)if(!seen[u]){vector<int>o;for(int x:T){int v=mulv(u,x);if(!seen[v]){seen[v]=1;o.push_back(v);}}if((int)o.size()==Q&&sidon(o))orb.push_back(o);}
 printf("k=%d orbits (full, Sidon) %zu\n",K,orb.size());
 // candidates compatible with T
 vector<vector<int>> L;set<vector<int>> dedup;
 for(auto&o:orb)for(int x=0;x<N;x++){vector<int>b;for(int v:o)b.push_back(addv(v,x));vector<int>S=T;bool dis=true;for(int v:b)if(ts.count(v)){dis=false;break;}if(!dis)continue;S.insert(S.end(),b.begin(),b.end());if(sidon(S)){sort(b.begin(),b.end());if(dedup.insert(b).second)L.push_back(b);}}
 printf("blocks compatible with T*: %zu\n",L.size());
 // DFS for M blocks total
 long best=1;vector<int> bestS=T;long cnt[8]={0};
 function<void(vector<int>&,int,int)> dfs=[&](vector<int>&S,int start,int depth){cnt[depth]++;if(depth>best){best=depth;bestS=S;}
  if(depth==M)return;for(int i=start;i<(int)L.size();i++){vector<int>S2=S;S2.insert(S2.end(),L[i].begin(),L[i].end());set<int> u(S2.begin(),S2.end());if(u.size()!=S2.size())continue;if(sidon(S2)){dfs(S2,i+1,depth+1);if(best==M)return;}}};
 vector<int>S=T;dfs(S,0,1);
 printf("max blocks found %ld (target %d); sets with 2 blocks %ld, 3 blocks %ld, 4 blocks %ld\n",best,M,cnt[2],cnt[3],cnt[4]);
 // extend best by singles greedily
 vector<int> E=bestS;for(int x=0;x<N;x++){if(find(E.begin(),E.end(),x)!=E.end())continue;E.push_back(x);if(!sidon(E))E.pop_back();}
 printf("best union %zu, after greedy singles %zu\n",bestS.size(),E.size());for(int v:E)printf("%o ",v);puts("");}
 else if(mode=="cosets"){
 int d=atoi(argv[3]);vector<int>C;for(int i=0;i<Q;i+=Q/d)C.push_back(T[i]);
 mt19937 rng(atoi(argv[4]));int bestn=0;vector<int>hist(200,0);
 for(int rs=0;rs<atoi(argv[5]);rs++){vector<int>S;int fail=0;while(fail<4000){int u=rng()%N,x=rng()%N;if(u==0){continue;}vector<int>S2=S;bool ok=true;set<int>b;for(int c:C)b.insert(addv(mulv(u,c),x));if((int)b.size()!=d){fail++;continue;}for(int v:b){if(find(S.begin(),S.end(),v)!=S.end())ok=false;S2.push_back(v);}if(ok&&sidon(S2)){S=S2;fail=0;}else fail++;}
  for(int x=0;x<N;x++){if(find(S.begin(),S.end(),x)!=S.end())continue;S.push_back(x);if(!sidon(S))S.pop_back();}
  hist[S.size()]++;bestn=max(bestn,(int)S.size());}
 printf("k=%d block size %d: best %d; ",K,d,bestn);for(int i=0;i<200;i++)if(hist[i])printf("%d:%d ",i,hist[i]);puts("");}
 else if(mode=="digits"){
 // candidates: t + 2a + 4h, t in T u {0}, a in A (m random Teichmuller elements or 0), h any
 int m=atoi(argv[3]);mt19937 rng(atoi(argv[4]));int iters=atoi(argv[5]);vector<int>T0=T;T0.push_back(0);
 for(int trial=0;trial<atoi(argv[6]);trial++){vector<int>A;while((int)A.size()<m){int a=T0[rng()%T0.size()];if(find(A.begin(),A.end(),a)==A.end())A.push_back(a);}
  vector<int>X;for(int t0:T0)for(int a:A)for(int h=0;h<N;h++){bool z=true;for(int i=0;i<K;i++)if(((h>>(3*i))&7)>1)z=false;if(!z)continue;int v=addv(t0,addv(addv(a,a),mulv(4,h)));X.push_back(v);}
  sort(X.begin(),X.end());X.erase(unique(X.begin(),X.end()),X.end());
  vector<int>S,best;for(int it=0;it<iters;it++){vector<int>S2=S;int r=1+rng()%4;for(int j=0;j<r&&!S2.empty();j++){S2.erase(S2.begin()+rng()%S2.size());}
   shuffle(X.begin(),X.end(),rng);for(int x:X){if(find(S2.begin(),S2.end(),x)!=S2.end())continue;S2.push_back(x);if(!sidon(S2))S2.pop_back();}
   if(S2.size()>=S.size())S=S2;if(S.size()>best.size())best=S;}
  printf("k=%d m=%d |X|=%zu A=",K,m,X.size());for(int a:A)printf("%o ",a);printf(" best %zu\n",best.size());fflush(stdout);}
}
}
