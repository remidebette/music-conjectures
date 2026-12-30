// Search for a stuck half row: a band of consecutive notes (or triads), and a path through all of it from a root that has a
// neighbour outside, whose free end, moved by backbites with the root kept, never has a neighbour outside.
// Two such halves joined at their roots would be a row that backbites never close, as in Paths/BackbiteStuck.lean.
// Every path of the band when there are at most 3 000 000, else a random walk of so many seconds. Search, not proof.
// Build: g++ -O2 -std=c++17 -o out/backbite_band scripts/backbite_band.cpp
// Use:   out/backbite_band notes 26 1 3 10        26 notes in a row, steps 1 and 3, 10 seconds
//        out/backbite_band triads 30 2 5 10 2     30 up and 30 down triads: up x is joined to down x, x - 2, x - 5; the
//                                                 down ones run from -2 to 27
//        out/backbite_band s3 10 0 0 10           control: 10 layers of the graph of BackbiteStuck.lean, where some exist
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_set>
#include <random>
#include <chrono>
#include <algorithm>
using namespace std;typedef unsigned long long U;typedef string Pt;
static int N;static vector<int> nb[128];static bool bd[128];static mt19937_64 rng;static unordered_set<Pt> done_;
static int closed_(const Pt&p0,size_t lim){ // free end last; returns class size if stuck, 0 if an end on the border, -1 too big
 if(bd[(int)p0.back()])return 0;vector<Pt>f{p0};unordered_set<Pt>V{p0};int pos[128];for(size_t i=0;i<f.size();i++){Pt p=f[i];for(int j=0;j<N;j++)pos[(int)p[j]]=j;int e=p.back();for(int v:nb[e]){int j=pos[v];if(j==N-2)continue;Pt q=p;reverse(q.begin()+j+1,q.end());if(bd[(int)q.back()])return 0;if(V.insert(q).second)f.push_back(q);}if(f.size()>lim)return -1;}return f.size();}
static Pt cur;static vector<Pt> all;static size_t capa;static bool ov;static long cnt;static int found;static int best;static Pt bestp;
static bool reach(int h,const vector<char>&u,int left){static thread_local vector<int>st;vector<char>s=u;st.assign(1,h);int c=0;while(!st.empty()){int x=st.back();st.pop_back();for(int v:nb[x])if(!s[v]){s[v]=1;c++;st.push_back(v);}}return c==left;}
static void go(vector<char>&u){if(ov)return;if((int)cur.size()==N){cnt++;int c=closed_(cur,5000);if(c>0){found++;if(!best||c<best){best=c;bestp=cur;}}if(cnt>(long)capa)ov=true;return;}int h=cur.back();if(!reach(h,u,N-cur.size()))return;for(int v:nb[h])if(!u[v]){u[v]=1;cur+=(char)v;go(u);cur.pop_back();u[v]=0;}}
int main(int ac,char**av){string k=av[1];int L=atoi(av[2]),a=atoi(av[3]),b=atoi(av[4]),s=0;double T=atof(av[5]);if(k=="triads")s=atoi(av[6]);rng.seed(7);
 if(k=="notes"){N=L;for(int x=0;x<N;x++){for(int d:{a,-a,b,-b}){int y=x+d;if(y>=0&&y<N)nb[x].push_back(y);else bd[x]=true;}}}
 else if(k=="s3"){N=6*L;int pm[6][3]={{0,1,2},{1,0,2},{1,2,0},{2,0,1},{0,2,1},{2,1,0}};auto id=[&](int*q){for(int i=0;i<6;i++)if(!memcmp(pm[i],q,sizeof pm[0]))return i;return -1;};auto ml=[&](int g,int*h){int q[3];for(int i=0;i<3;i++)q[i]=pm[g][h[i]];return id(q);};int A[3]={1,0,2},B[3]={1,2,0},Bi[3]={2,0,1};for(int l=0;l<L;l++)for(int g=0;g<6;g++){int v=6*l+g;nb[v].push_back(6*l+ml(g,A));if(l+1<L)nb[v].push_back(6*(l+1)+ml(g,B));else bd[v]=true;if(l>0)nb[v].push_back(6*(l-1)+ml(g,Bi));else bd[v]=true;}}
 else{N=2*L;for(int x=0;x<L;x++)for(int r:{0,a,b}){int z=x-r+s;if(z>=0&&z<L){nb[2*x].push_back(2*z+1);nb[2*z+1].push_back(2*x);}else bd[2*x]=true;}for(int z=0;z<L;z++)for(int r:{0,a,b}){int x=z-s+r;if(x<0||x>=L)bd[2*z+1]=true;}}
 bool ex=true;capa=(size_t)3000000;
 for(int r=0;r<N&&!ov;r++)if(bd[r]){vector<char>u(N,0);u[r]=1;cur=string(1,(char)r);go(u);}
 long steps=0;if(ov){ex=false;ov=false;// random: two-ended walk
  capa=1;cnt=0;Pt p;{ // a first path: greedy with restarts through go
   for(int r=0;r<N&&p.empty();r++){vector<char>u(N,0);u[r]=1;cur=string(1,(char)r);struct G{static bool f(vector<char>&u,long&st){if(++st>2000000)return false;if((int)cur.size()==N)return true;int h=cur.back();if(!reach(h,u,N-cur.size()))return false;vector<int>w=nb[h];shuffle(w.begin(),w.end(),rng);for(int v:w)if(!u[v]){u[v]=1;cur+=(char)v;if(f(u,st))return true;cur.pop_back();u[v]=0;}return false;}};long st=0;if(G::f(u,st))p=cur;}}
  if(!p.empty()){auto t0=chrono::steady_clock::now();while(true){if((++steps&255)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>T)break;if(rng()&1)reverse(p.begin(),p.end());int e=p.back();int v=nb[e][rng()%nb[e].size()];int j=p.find((char)v);if(j<N-2)reverse(p.begin()+j+1,p.end());for(int d=0;d<2;d++){Pt q=d?Pt(p.rbegin(),p.rend()):p;if(bd[(int)q[0]]&&!bd[(int)q.back()]){int c=closed_(q,5000);if(c>0){found++;if(!best||c<best){best=c;bestp=q;}}}}}}}
 printf("%s L=%d %d %d s=%d N=%d %s %ld stuck %d least class %d",k.c_str(),L,a,b,s,N,ex?"all":"walk",ex?cnt:steps,found,best);if(best){printf(" :");for(char c:bestp)printf(" %d",(int)c);}puts("");}
