// The step of the induction on the number of joints, on random examples (notes/problems/arxiv-2610.05068.md, "Two steps may
// be exchanged"). Shares no code with backbite_joints.cpp. P is m stretches of a cycle D, in random order, direction and
// lengths; moves join Hamiltonian paths at most JP steps apart, and a path to any opening of a cycle that contains all its
// steps but at most JP + 1. Won: fewer joints, or as many and (meas = 1) the sorted list of stretch lengths larger.
// "depth d": d named paths were enough, for every answer of the opponent on where their crossings are.
//
// Build:  g++ -w -O3 -march=native -std=c++20 -pthread -o out/backbite_joints_random scripts/backbite_joints_random.cpp
// Use:    JP=2 out/backbite_joints_random m max_vertices max_length depth seconds meas
//         MX=1: only the longest stretch counts; NB=1: only name paths at most one step away from P
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std;typedef __uint128_t B;static int pc(B x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
static int JP=getenv("JP")?atoi(getenv("JP")):2;
struct G{int n,J;vector<vector<int>> id;vector<vector<int>> ad;int m=0;B D=0,P=0;G(int n,int J):n(n),J(J),id(n,vector<int>(n,-1)),ad(n){}int e(int a,int b){if(id[a][b]<0){id[a][b]=id[b][a]=m++;ad[a].push_back(b);ad[b].push_back(a);if(m>127)abort();}return id[a][b];}};
struct H{B e;vector<int> v;};
static vector<int> prof(const G&g,const vector<int>&v){vector<int> r;int c=1;for(int i=1;i<g.n;i++){if(g.D>>g.id[v[i-1]][v[i]]&1)c++;else{r.push_back(c);c=1;}}r.push_back(c);sort(r.rbegin(),r.rend());static int MX=getenv("MX")?atoi(getenv("MX")):0;if(MX&&(int)r.size()>MX)r.resize(MX);return r;}
// 1 = win, 0 = no; K = class
static bool cls(const G&g,const vector<int>&p0,vector<H>&K,bool meas){vector<H> hs;vector<B> cy;vector<int> v;vector<char> us(g.n);function<void(B)> f=[&](B e){if((int)v.size()==g.n){if(v[0]<v.back())hs.push_back({e,v});if(v[0]==0&&g.id[0][v.back()]>=0)cy.push_back(e|(B)1<<g.id[0][v.back()]);return;}for(int y:g.ad[v.back()])if(!us[y]){us[y]=1;int x=v.back();v.push_back(y);f(e|(B)1<<g.id[x][y]);v.pop_back();us[y]=0;}};
 for(int i=0;i<g.n;i++){us[i]=1;v={i};f(0);us[i]=0;}v.clear();auto pr=prof(g,p0);auto good=[&](const H&h){int j=pc(h.e&~g.D);return j<g.J||(meas&&j==g.J&&prof(g,h.v)>pr);};
 vector<char> a(hs.size()),c(cy.size());K.clear();vector<int> q;for(size_t i=0;i<hs.size();i++)if(hs[i].e==g.P){q.push_back(i);a[i]=1;}if(q.empty())abort();for(size_t h=0;h<q.size();h++){auto&x=hs[q[h]];if(good(x))return true;K.push_back(x);for(size_t i=0;i<hs.size();i++)if(!a[i]&&pc(x.e&~hs[i].e)<=JP){a[i]=1;q.push_back(i);}for(size_t z=0;z<cy.size();z++)if(!c[z]&&pc(x.e&~cy[z])<=JP+1){c[z]=1;for(size_t i=0;i<hs.size();i++)if(!a[i]&&pc(hs[i].e&~cy[z])<=JP+1){a[i]=1;q.push_back(i);}}}return false;}
static bool win(const G&g,const vector<int>&p0,int d,bool meas){vector<H> K,t;if(cls(g,p0,K,meas))return true;if(!d)return false;vector<vector<G>> op;static int NB=getenv("NB")?atoi(getenv("NB")):99;for(auto&h:K){if(pc(h.e&~g.P)>NB)continue;vector<G> r;for(int i=0;i+1<g.n;i++){G x=g;if(h.v[0]!=h.v[i+1])x.e(h.v[0],h.v[i+1]);if(h.v.back()!=h.v[i])x.e(h.v.back(),h.v[i]);if(!cls(x,p0,t,meas))r.push_back(x);}if(r.empty())return true;op.push_back(r);}
 if(d==1)return false;sort(op.begin(),op.end(),[](auto&a,auto&b){return a.size()<b.size();});for(size_t k=0;k<op.size()&&k<6;k++){bool ok=true;for(auto&x:op[k])if(!win(x,p0,d-1,meas)){ok=false;break;}if(ok)return true;}return false;}
int main(int c,char**a){int m=atoi(a[1]),N=atoi(a[2]),mx=atoi(a[3]),D=atoi(a[4]),tm=atoi(a[5]);bool meas=atoi(a[6]);long cnt[8]={},bad=0;mutex mu;auto t0=time(0);vector<thread> th;for(int k=0;k<20;k++)th.emplace_back([&,k]{mt19937 g(k*77+5);while(time(0)-t0<tm){vector<int> L(m),pr(m),s(m);int n=0;for(auto&x:L){x=1+g()%mx;n+=x;}if(n>N)continue;iota(pr.begin(),pr.end(),0);shuffle(pr.begin(),pr.end(),g);for(auto&x:s)x=g()%2;vector<int> st(m+1);for(int i=0;i<m;i++)st[i+1]=st[i]+L[i];vector<int> P;for(int x:pr)for(int i=0;i<L[x];i++)P.push_back(s[x]?st[x+1]-1-i:st[x]+i);G w(n,m-1);for(int i=0;i<n;i++)w.D|=(B)1<<w.e(i,(i+1)%n);for(int i=0;i+1<n;i++)w.P|=(B)1<<w.e(P[i],P[i+1]);if(pc(w.P&~w.D)!=m-1)continue;int d=0;while(d<=D&&!win(w,P,d,meas))d++;lock_guard<mutex> lo(mu);cnt[d]++;if(d>D&&bad++<8){printf("not within %d:",D);for(int i=0;i<m;i++)printf(" %c%d(%d)",s[pr[i]]?'-':'+',pr[i],L[pr[i]]);puts("");}}});for(auto&t:th)t.join();printf("m=%d n<=%d meas %d:",m,N,meas);for(int d=0;d<=D;d++)printf(" depth%d %ld",d,cnt[d]);printf(" beyond %ld\n",cnt[D+1]);}
