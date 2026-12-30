// Notes in layers: every row, and how many extra rungs backbites need to reach a row with fewer rungs.
// A ring of m layers of k notes; going once round it leads t lines further. A rung joins two notes of a
// layer, a rail two notes of the same line in neighbouring layers. Rows are listed from note 0, enough by
// symmetry. "stuck": no row with fewer rungs is reached by backbites that never add one.
// Enumeration, not proof. At most 48 notes. (notes/problems/arxiv-2610.05068.md)
//   g++ -O3 -march=native -fopenmp -std=c++17 -o backbite_rungs scripts/backbite_rungs.cpp
//   ./backbite_rungs k m t seconds     ("NOT ALL" when the time runs out)
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; int k,m,t,n; int nb[64][4]; int lay[64];
struct Row{ unsigned char v[48]; }; 
static inline string str(const Row&r){ const unsigned char*a=r.v; if(a[0]<a[n-1]) return string((const char*)a,n); string s((const char*)a,n); reverse(s.begin(),s.end()); return s; }
template<class F> void moves(const Row&r,F f){ int pos[64]; for(int i=0;i<n;i++)pos[r.v[i]]=i; for(int e=0;e<2;e++){ int x=e?r.v[n-1]:r.v[0]; for(int w=0;w<4;w++){ int y=nb[x][w],p=pos[y]; bool dup=false; for(int u=0;u<w;u++)dup|=nb[x][u]==y; if(dup)continue; int gain=w>1; if(!e){ if(p<2)continue; int z=r.v[p-1]; if(f(gain-(lay[z]==lay[y]),e,p))return; } else { if(p>n-3)continue; int z=r.v[p+1]; if(f(gain-(lay[z]==lay[y]),e,p))return; } } } }
Row turned(const Row&r,int e,int p){ Row s=r; if(!e) reverse(s.v,s.v+p); else reverse(s.v+p+1,s.v+n); return s; }
// true if a row with fewer rungs is reached with at most lim more on the way
bool frees(const Row&r,int lim,size_t&sz){ unordered_set<string>S; vector<pair<Row,int>>Q; Q.push_back({r,0}); S.insert(str(r)); for(size_t i=0;i<Q.size();i++){ Row u=Q[i].first; int h=Q[i].second; bool done=false; moves(u,[&](int d,int e,int p){ if(h+d<0){done=true;return true;} if(h+d<=lim){ Row s=turned(u,e,p); if(S.insert(str(s)).second)Q.push_back({s,h+d}); } return false; }); if(done){sz=S.size();return true;} if(S.size()>3000000){sz=0;return true;} } sz=S.size(); return false; }
int main(int c,char**a){ k=atoi(a[1]);m=atoi(a[2]);t=atoi(a[3]);n=k*m; double tl=atof(a[4]); double t0=omp_get_wtime();
 for(int v=0;v<n;v++){int i=v/k,l=v%k;lay[v]=i; nb[v][0]=i<m-1?v+k:(l+t)%k; nb[v][1]=i?v-k:(m-1)*k+(l+k-t%k)%k; nb[v][2]=i*k+(l+1)%k; nb[v][3]=i*k+(l+k-1)%k; }
 int rmin=__gcd(k,t%k?t%k:k)-1; long total=0,stuck=0; map<int,long>need; map<pair<int,int>,int>szs; size_t big=0; Row bad; int badneed=-1; bool cut=false; long huge=0;
 // beginnings
 vector<vector<int>>B={{0}}; for(int d=0;d<9;d++){vector<vector<int>>C;for(auto&p:B){set<int>N(nb[p.back()],nb[p.back()]+4);for(int w:N)if(find(p.begin(),p.end(),w)==p.end()){auto q=p;q.push_back(w);C.push_back(q);}}B=C;}
 #pragma omp parallel for schedule(dynamic,1)
 for(size_t b=0;b<B.size();b++){ if(omp_get_wtime()-t0>tl){cut=true;continue;} Row r; bool u[64]={0}; int len=0; for(int x:B[b]){r.v[len++]=x;u[x]=true;} long tot=0,st=0; map<int,long>nd; map<pair<int,int>,int>zz; size_t bg=0;
  function<void()>go=[&]{ if(len==n){ int ru=0;for(int i=0;i+1<n;i++)ru+=lay[r.v[i]]==lay[r.v[i+1]]; if(ru<=rmin)return; tot++; bool dn=false; moves(r,[&](int d,int,int){ if(d<0)dn=true; return dn; }); if(dn)return; size_t z; if(frees(r,0,z))return; st++; zz[{ru,(int)z}]++; for(int l=1;;l++){ if(frees(r,l,z)){ nd[l]++; bg=max(bg,z); if(!z){
      #pragma omp atomic
      huge++;
      } 
      #pragma omp critical
      if(l>badneed){badneed=l;bad=r;} 
      break; } if(l>20)break; } return; }
   int x=r.v[len-1]; int seen[4]; int ns=0; int lone=-1; for(int w=0;w<4;w++){int y=nb[x][w]; bool d=u[y]; for(int j=0;j<ns;j++)d|=seen[j]==y; if(d)continue; int f=0; int q[4];int nq=0; for(int j=0;j<4;j++){int g=nb[y][j];bool dd=false;for(int h=0;h<nq;h++)dd|=q[h]==g;if(dd)continue;q[nq++]=g;f+=!u[g];} if(f==0&&len<n-1){ continue; } if(f==1){ if(lone>=0) lone=99; else lone=y; } seen[ns++]=y; }
   // two neighbours with one free note left: one must be next, the other is the last note; no more pruning than that
   for(int j=0;j<ns;j++){int y=seen[j];u[y]=true;r.v[len++]=y;go();len--;u[y]=false;} };
  go();
  #pragma omp critical
  { total+=tot;stuck+=st;big=max(big,bg);for(auto&x:nd)need[x.first]+=x.second;for(auto&x:zz)szs[x.first]+=x.second; } }
 printf("k %d m %d t %d%s: %ld rows from note 0, %ld stuck; extra rungs needed:",k,m,t,cut?" (NOT ALL)":"",total,stuck);for(auto&x:need)printf(" %d: %ld",x.first,x.second);printf("; largest search %zu (%ld cut off); set sizes:",big,huge);map<int,long>zs;for(auto&x:szs)zs[x.first.second]+=x.second;for(auto&x:zs)printf(" %d:%ld",x.first,x.second);if(badneed>1){printf(" row");for(int i=0;i<n;i++)printf(" %d",bad.v[i]);}printf("  %.0f s\n",omp_get_wtime()-t0);fflush(stdout);}
