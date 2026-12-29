// Two steps on n notes, a rail p and a jump q: how many backbites take a jump away from each row (all rows, up to symmetry).
// -1 is a row that never loses one, whatever the number of backbites and of jumps on the way. Enumeration, not proof.
// Build:  g++ -O2 -std=c++17 -o out/backbite_resist scripts/backbite_resist.cpp
// Use:    n p q, rows shown, 0, show the rows that need this many backbites or more
//         out/backbite_resist 24 3 4 5 0 4
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; int n,p,q; int d4[4];
vector<U> R; int row[64]; bool in[64];
U canon(const int*r){ U best=~0ull; for(int rv=0;rv<2;rv++){ U a=0,b=0; for(int i=0;i+1<n;i++){ int x=rv?r[n-1-i]:r[i],y=rv?r[n-2-i]:r[i+1]; int d=((y-x)%n+n)%n; int c=d==p?0:d==n-p?1:d==q?2:3; a=a<<2|c; b=b<<2|(c^1);} best=min(best,min(a,b)); } return best; }
void dec(U c,int*r){ r[0]=0; for(int i=0;i+1<n;i++){ int k=(c>>(2*(n-2-i)))&3; r[i+1]=(r[i]+d4[k]+n)%n; } }
int J(U c){ return __builtin_popcountll(c&0xAAAAAAAAAAAAAAAAull); }
void go(int k){ if(k==n){ U c=canon(row); U m=0; for(int i=0;i+1<n;i++){int d=((row[i+1]-row[i])%n+n)%n; m=m<<2|(d==p?0:d==n-p?1:d==q?2:3);} if(c==m) R.push_back(c); return; }
  // prune: a missing note with no free neighbour
  for(int e=0;e<4;e++){ int v=(row[k-1]+d4[e]+n)%n; if(in[v]) continue; in[v]=true; row[k]=v; go(k+1); in[v]=false; } }
int main(int c,char**v){ n=atoi(v[1]);p=atoi(v[2]);q=atoi(v[3]); int show=c>4?atoi(v[4]):3; d4[0]=p;d4[1]=-p;d4[2]=q;d4[3]=-q; row[0]=0;in[0]=true; go(1); sort(R.begin(),R.end());
  int N=R.size(); vector<int> f(N); iota(f.begin(),f.end(),0); function<int(int)> F=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;}; vector<char> low(N);
  int H=c>5?atoi(v[5]):3; int r[64],s[64],pos[64]; vector<array<int,8>> E(N); vector<int> Jv(N); vector<vector<int>> lev(n);
  for(int i=0;i<N;i++){ E[i].fill(-1); int z=0; dec(R[i],r); Jv[i]=J(R[i]); lev[Jv[i]].push_back(i); for(int rv=0;rv<2;rv++){ if(rv) reverse(r,r+n); for(int k=0;k<n;k++)pos[r[k]]=k; for(int e=0;e<4;e++){ int w=pos[(r[0]+d4[e]+n)%n]; if(w<2) continue; memcpy(s,r,sizeof s); reverse(s,s+w); U t=canon(s); E[i][z++]=lower_bound(R.begin(),R.end(),t)-R.begin(); } } }
  // number of backbites to a row with fewer jumps
  printf("n=%d rail %d jump %d rows %d\n",n,p,q,N); vector<int> D(N,-1),seen(N,-1); map<int,map<int,int>> h; int MX=atoi(v[6]);
  for(int i=0;i<N;i++){ vector<int> a={i},b; seen[i]=i; int d=0; while(!a.empty()&&D[i]<0){ d++; b.clear(); for(int x:a) for(int e:E[x]) if(e>=0&&seen[e]!=i){ seen[e]=i; if(Jv[e]<Jv[i]) D[i]=d; b.push_back(e);} swap(a,b); if(d>=40) break; } h[D[i]][Jv[i]]++; }
  for(auto&x:h){ printf("  %d backbites:",x.first); for(auto&y:x.second) printf(" J%d:%d",y.first,y.second); puts(""); }
  int z=0; for(int i=0;i<N;i++) if((D[i]<0||D[i]>=MX)&&z++<show){ dec(R[i],r); printf("   [%d] J=%d: ",D[i],Jv[i]); for(int k=0;k<n;k++){ if(k){int d=((r[k]-r[k-1])%n+n)%n; printf(d==p||d==n-p?" ":" | ");} printf("%d",r[k]>n/2?r[k]-n:r[k]);} puts(""); } }
