// Two steps on n notes, a rail p and a jump q: the closed rows that lose no jump by a few backbites near the place where they
// are cut, and the cycles stuck at each of their jumps; are these made of squares (rails s-p~s and s-p+q~s+q out, jumps s~s+q
// and s-p~s-p+q in)? Enumeration, not proof.
// Build:  g++ -O2 -std=c++17 -o out/backbite_cuts scripts/backbite_cuts.cpp
// Use:    n p q, cycles shown, most backbites, how far from the cut, jumps allowed on the way, notes shown round the cut
//         out/backbite_cuts 24 3 4 2 5 9 1 5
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
  int MX=atoi(v[5]),W=atoi(v[6]),UP=atoi(v[7]); int r[64]; auto rl=[&](int x,int y){int d=((y-x)%n+n)%n; return d==p||d==n-p;}; auto adj=[&](int x,int y){int d=((y-x)%n+n)%n; return d==p||d==n-p||d==q||d==n-q;};
  // rows closed by a jump; which can lose a jump by at most MX backbites whose ends and pivots stay within W of the cut
  vector<char> st(N,0); vector<int> cl; long nst=0; map<int,int> h;
  for(int i=0;i<N;i++){ dec(R[i],r); if(!adj(r[0],r[n-1])||rl(r[0],r[n-1])) continue; cl.push_back(i); int j0=J(R[i]); auto far=[&](int x){int d=((x-r[0])%n+n)%n; return min(d,n-d)>W;};
    set<vector<int>> S; vector<pair<vector<int>,int>> a={{vector<int>(r,r+n),j0}},b; S.insert(a[0].first); int D=-1;
    for(int d=1;d<=MX&&D<0&&!a.empty();d++){ b.clear(); for(auto&[x0,j]:a){ if(D>=0) break; for(int fl=0;fl<2&&D<0;fl++){ vector<int> x=x0; if(fl) reverse(x.begin(),x.end());
      for(int e=0;e<4;e++){ int w=(x[0]+d4[e]+n)%n; if(far(w)) continue; int k=find(x.begin(),x.end(),w)-x.begin(); if(k<2||far(x[k-1])) continue; int nj=j+(e>=2)-(rl(x[k-1],w)?0:1); if(nj>j0+UP) continue; vector<int> y=x; reverse(y.begin(),y.begin()+k); vector<int> yr(y.rbegin(),y.rend()); if(fl) swap(y,yr); if(!S.insert(y).second) continue; if(nj<j0||(nj==j0&&rl(y[0],y[n-1]))) {D=d;break;} b.push_back({y,nj}); } } } swap(a,b); }
    h[D]++; if(D<0){st[i]=1;nst++;} }
  printf("n=%d rail %d jump %d closed rows %zu, stuck at the cut %ld;",n,p,q,cl.size(),nst); for(auto&x:h) printf(" %d:%d",x.first,x.second); puts("");
  set<int> seen; int z=0,sqn=0,bad=0; map<int,int> cy; map<string,int> views; int VW=atoi(v[8]);
  for(int i:cl) if(st[i]){ dec(R[i],r); vector<int> x(r,r+n); vector<int> ids; bool all=true; for(int k=0;k<n;k++){ if(!rl(x[k],x[(k+1)%n])){ vector<int> y; for(int m=1;m<=n;m++) y.push_back(x[(k+m)%n]); int o=y[0]; for(int&a:y) a=((a-o)%n+n)%n; int id=lower_bound(R.begin(),R.end(),canon(y.data()))-R.begin(); ids.push_back(id); if(!st[id]) all=false; } }
    // view near the cut
    { string b; for(int rv=0;rv<2;rv++) for(int sg=1;sg>=-1;sg-=2){ vector<int> y(r,r+n); if(rv) reverse(y.begin(),y.end()); string t; int o=y[0]; bool gap=false; for(int k=0;k<n;k++){ int d=((sg*(y[k]-o))%n+n)%n; if(d>n/2)d-=n; if(abs(d)<=VW){ if(gap) t+=" .."; if(k&&!gap) t+=rl(y[k-1],y[k])?" ":" | "; else if(gap) t+=" "; t+=to_string(d); gap=false;} else gap=true; } if(b.empty()||t<b) b=t; } views[b]++; }
    if(!all) continue; int m=*min_element(ids.begin(),ids.end()); if(!seen.insert(m).second) continue; cy[ids.size()]++; { // every jump in a square with another jump, its two rails missing
      vector<int> nx(n),pv(n); for(int k=0;k<n;k++){ nx[x[k]]=x[(k+1)%n]; pv[x[(k+1)%n]]=x[k]; } auto con=[&](int a,int b){a=(a%n+n)%n;b=(b%n+n)%n; return nx[a]==b||pv[a]==b;}; bool sq=true; for(int v=0;v<n;v++) if(con(v,v+q)){ bool f=false; for(int e=-1;e<=1;e+=2) if(con(v+e*p,v+e*p+q)&&!con(v,v+e*p)&&!con(v+q,v+q+e*p)) f=true; if(!f) sq=false; } if(sq) sqn++; else if(bad++<3){ printf("   NOT SQUARES %zu jumps: ",ids.size()); for(int k=0;k<n;k++){ if(k) printf(rl(x[k-1],x[k])?" ":" | "); int a=((x[k]-x[0])%n+n)%n; printf("%d",a>n/2?a-n:a);} puts(""); } }
    if(z++<show){ printf("   cycle with %zu jumps: ",ids.size()); int o=x[0]; for(int k=0;k<n;k++){ if(k) printf(rl(x[k-1],x[k])?" ":" | "); int a=((x[k]-o)%n+n)%n; printf("%d",a>n/2?a-n:a);} puts(""); } }
  printf("  cycles stuck at every jump:"); for(auto&x:cy) printf(" %d jumps:%d",x.first,x.second); printf("; made of squares %d, not %d\n",sqn,bad); if(!show) return 0; vector<pair<int,string>> vv; for(auto&x:views) vv.push_back({x.second,x.first}); sort(vv.rbegin(),vv.rend()); printf("  %zu views\n",vv.size()); for(size_t k=0;k<vv.size()&&k<(size_t)show*2;k++) printf("    %d x %s\n",vv[k].first,vv[k].second.c_str()); }
