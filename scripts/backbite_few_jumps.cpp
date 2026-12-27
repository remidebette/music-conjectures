// Two steps on many notes, a rail p and a jump q: rows with few jumps, made from the rings of rails by one trail between the two
// ends (rail out, jump in, rail out, ...) and by squares; how many backbites take a jump away (-1: more than the bound; a rise
// of one jump on the way is allowed). A sample of rows, not all of them.
// Build:  g++ -O2 -std=c++17 -o out/backbite_few_jumps scripts/backbite_few_jumps.cpp
// Use:    n p q, most jumps of the trail, most backbites, squares, rows shown
//         out/backbite_few_jumps 50 3 4 1 9 2 0
#include <bits/stdc++.h>
using namespace std; int n,p,q,MX; typedef vector<int> V;
int md(int a){return (a%n+n)%n;} bool rl(int x,int y){int d=md(y-x);return d==p||d==n-p;} bool adj(int x,int y){int d=md(y-x);return d==p||d==n-p||d==q||d==n-q;}
int dist(const V&r,int j0,int up){ if(rl(r[0],r[n-1])) return 0; set<V> S{r}; vector<pair<V,int>> a{{r,j0}},b; for(int d=1;d<=MX;d++){ b.clear(); for(auto&[x0,j]:a) for(int fl=0;fl<2;fl++){ V x=x0; if(fl) reverse(x.begin(),x.end()); for(int e:{p,-p,q,-q}){ int w=md(x[0]+e); int k=find(x.begin(),x.end(),w)-x.begin(); if(k<2) continue; int nj=j+(abs(e)==q)-(rl(x[k-1],w)?0:1); if(nj<j0) return d; if(nj>j0+up) continue; V y=x; reverse(y.begin(),y.begin()+k); if(nj==j0&&rl(y[0],y[n-1])) return d; if(fl) reverse(y.begin(),y.end()); if(S.insert(y).second) b.push_back({y,nj}); } } swap(a,b);} return -1; }
int main(int c,char**v){ n=atoi(v[1]);p=atoi(v[2]);q=atoi(v[3]); int JM=atoi(v[4]); MX=atoi(v[5]); int SQ=atoi(v[6]); int show=atoi(v[7]);
  map<int,map<int,long>> H; int z=0; long rows=0;
  // rail i: i~i+p ; jump i: i~i+q
  function<void(int,int,vector<char>&,vector<char>&,int,int)> go=[&](int x,int j,vector<char>&R,vector<char>&Q,int a,int sq){ // x: current vertex, about to take away a rail
    for(int e=1;e>=-1;e-=2){ int y=md(x+e*p); int i=e>0?x:y; if(!R[i]) continue; R[i]=0; // may end here at y
      { // build the row
        V r; vector<char> in(n); int u=a,pr=-1; bool ok=true; r.push_back(u); in[u]=1; while(1){ int nx=-1; for(int f:{p,-p,q,-q}){ int w=md(u+f); if(w==pr||in[w]) continue; bool ed= f==p?R[u]:f==-p?R[w]:f==q?Q[u]:Q[w]; if(ed){nx=w;break;} } if(nx<0) break; pr=u;u=nx;in[u]=1;r.push_back(u);} if((int)r.size()==n&&u==y&&ok){ rows++; int J=0; for(int k=0;k+1<n;k++) J+=!rl(r[k],r[k+1]); if(J>0){ int d=dist(r,J,1); H[d][J]++; if(d<0&&z++<show){ printf("  J=%d: ",J); for(int k=0;k<n;k++){ if(k) printf(rl(r[k-1],r[k])?" ":" | "); int t=md(r[k]-r[0]); printf("%d",t>n/2?t-n:t);} puts(""); } } } }
      if(j<JM) for(int g=1;g>=-1;g-=2){ int w=md(y+g*q); int k=g>0?y:w; if(Q[k]) continue; if(w==a) continue; Q[k]=1; go(w,j+1,R,Q,a,sq); Q[k]=0; }
      R[i]=1; } };
  vector<char> R(n,1),Q(n,0);
  function<void(int,int,vector<char>&,vector<char>&)> add=[&](int k,int s0,vector<char>&R1,vector<char>&Q1){ if(!k){ go(0,0,R1,Q1,0,0); return; }
    for(int s=s0;s<n;s++){ if(!R1[md(s-p)]||!R1[md(s-p+q)]||Q1[s]||Q1[md(s-p)]) continue; auto R2=R1,Q2=Q1; R2[md(s-p)]=0; R2[md(s-p+q)]=0; Q2[s]=1; Q2[md(s-p)]=1; add(k-1,s+1,R2,Q2);} }; add(SQ,0,R,Q);
  printf("n=%d rail %d jump %d, trail of at most %d jumps, %d square: %ld rows\n",n,p,q,JM,SQ,rows); for(auto&x:H){ printf("   %d backbites:",x.first); for(auto&y:x.second) printf(" J%d:%ld",y.first,y.second); puts(""); } }
