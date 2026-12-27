// Two steps on n notes, n large (or n = MOD): a tree of cases in which a few backbites lower the number of jumps of a row.
// Search, not proof; nothing in it is trusted: scripts/backbite_slide_cert.py makes certificates of the trees for steps 1
// and 3, which the kernel checks (MusicConjectures/Paths/BackbiteOneThree.lean); scripts/backbite_slide.py checks them too.
//
// Build:  g++ -O2 -std=c++17 -o out/backbite_slide scripts/backbite_slide.cpp
// Use:    OUT=out/tree.txt out/backbite_slide 1 3 4 1,3        rail 1, other step 3, at most 4 backbites, first step 1 or 3
//         OUT=out/tree12.txt MOD=12 out/backbite_slide 1 3 4 1,3   the same on 12 notes
//         out/backbite_slide 3 4 4 3,4 14 20                   thirds, depth 14, 20 of the open cases shown
//
// The row starts at 0. A state is what is known of it: pieces [a b c] in the order of the row, END when the last note is
// known. A case is closed when backbites, from either end, give fewer jumps (steps that are not the rail), or as many
// with the two ends a rail apart, or (steps 1 and 3) as many and the hypothesis of the slide. Otherwise the program asks
// where a note is (Q 0), what comes before it (Q 1) or after it (Q 2), and goes on with every answer.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
static int B,K,A1=1; static int nbs[4];
struct St{ vector<V> f; bool term=false; }; // term: last of last fragment is the end t
struct Q{int type,v; bool operator<(const Q&o)const{return tie(type,v)<tie(o.type,o.v);} }; // 0 locate v, 1 pred of v (first of its fragment), 2 succ of v (last)
static long nodes,leaves,opens; static int maxd; static map<string,int> openS; static int LIM; static int RAD=5; static double EX=1e-3, DW=0.2,PW=0.3; static int maxst;
static int MD=0; static int M(int v){ return MD? ((v%MD)+MD)%MD : v; }
static bool st(int a,int b,int k){ return MD? (M(a-b)==M(k)||M(b-a)==M(k)) : abs(a-b)==k; }
static bool rail(int a,int b){return st(a,b,A1);}
static bool inF(const St&s,int v,int&i,int&j){for(i=0;i<(int)s.f.size();i++)for(j=0;j<(int)s.f[i].size();j++)if(s.f[i][j]==v)return true;return false;}
struct Seg{V v;};
static map<Q,double> need;
static int LO=-1000000; static long spir=0; static bool usedS;
static bool strat1(const St&s, vector<V>&p,int delta,int d,int last,bool flip);
static vector<string> mv; static int SLIDE=1; static FILE*out=nullptr;
static bool slide(const vector<V>&p){ int x=p[0][0]; for(int e=-1;e<=1;e+=2){ map<int,int> k; int c=0; for(auto&g:p)for(int v:g) k[M((v-x)*e)]=c++;
  if(p[0].size()>1&&M((p[0][1]-x)*e)!=M(-3)&&k.count(M(1))&&k.count(M(2))&&k.count(M(4))&&k[M(2)]<k[M(1)]&&k[M(4)]<k[M(1)]&&((k.count(M(-1))&&k[M(-1)]>k[M(1)])||(k.count(M(-2))&&k[M(-2)]<k[M(1)]))) return true; } return false; }
static bool strat(const St&s, vector<V>&p,int delta,int d,int last){ if(strat1(s,p,delta,d,last,false)) return true; if(!s.term||d==K) return false;
  vector<V> r(p.rbegin(),p.rend()); for(auto&g:r) reverse(g.begin(),g.end()); mv.push_back("F"); if(strat1(s,r,delta,d,INT_MAX,true)) return true; mv.pop_back(); return false; }
static bool strat1(const St&s, vector<V>&p,int delta,int d,int last,bool flip){ // p: segments of the current row, first vertex known
  if(delta<0) return true; if(SLIDE&&delta<=0&&slide(p)){usedS=true;return true;}
  int x=p[0][0];
  if(s.term){int t=p.back().back(); if(rail(x,t)&&delta<=0) return true;}
  if(d==K) return false;
  double w=pow(0.12,d);
  for(int q=0;q<4;q++){ int y=M(x+nbs[q]); if(y==last) continue; int i,j; bool fnd=false; for(i=0;i<(int)p.size()&&!fnd;i++) for(j=0;j<(int)p[i].size();j++) if(p[i][j]==y){fnd=true;break;} i--;
    bool r=rail(x,y); 
    if(!fnd){ need[{0,y}]+=w*(r?1.5:1); continue; }
    if(i==0&&j==1) continue; 
    if(j==0){ // predecessor not known: which end of the first fragments is it
      int a,b; inF(s,y,a,b); int L=s.f[a].size(); 
      // y is an open end of its original fragment
      bool first=b==0, lst=b==L-1; Q z; if(first&&lst){ // single vertex: ask the side that comes before y now: orientation known from position
          // orientation: count of reversals is kept by comparing order of fragments: use marker
          z={3,y}; } else z={first?1:2,y};
      if(z.type==3){ need[{1,y}]+=w*(r?1.5:1); need[{2,y}]+=w*(r?1.5:1)*.5; }
      else need[z]+=w*(r?1.5:1); continue; }
    int u=p[i][j-1]; int nd=delta+(r?0:1)-(rail(u,y)?0:1);
    if(nd>1+0&&d+1>=K) continue;
    vector<V> z; V head(p[i].begin(),p[i].begin()+j), tail(p[i].begin()+j,p[i].end()); reverse(head.begin(),head.end());
    // reversed prefix followed by tail; the link x-y is now known, so join
    vector<V> pre; pre.push_back(head); for(int k=i-1;k>=0;k--){V g=p[k]; reverse(g.begin(),g.end()); pre.push_back(g);} pre.back().insert(pre.back().end(),tail.begin(),tail.end());
    for(size_t k=i+1;k<p.size();k++) pre.push_back(p[k]);
    mv.push_back(to_string(y)); if(strat(s,pre,nd,d+1,y)) { maxst=max(maxst,d+1); return true;} mv.pop_back(); }
  return false; }
static bool openEnd(const St&s,int v){ // can v still take an edge
  int i,j; if(!inF(s,v,i,j)) return true; int L=s.f[i].size(); if(j==0&&i>0) return true; if(j==L-1&&!(s.term&&i==(int)s.f.size()-1)) return true; return false; }
static bool dead(const St&s){ set<int> c; for(auto&g:s.f)for(int v:g)for(int q=0;q<4;q++)c.insert(M(v+nbs[q])); int one=s.term; 
  for(int v:c){int i,j; if(inF(s,v,i,j)) continue; int k=0; for(int q=0;q<4;q++) if(openEnd(s,M(v+nbs[q]))) k++; if(k==0) return true; if(k==1&&++one>1) return true;}
  // open ends must have a candidate
  for(size_t i=0;i<s.f.size();i++){ auto cand=[&](int v){int k=0;for(int q=0;q<4;q++){int u=M(v+nbs[q]);int a,b;if(!inF(s,u,a,b))k++;} return k;};
    if(i>0){int v=s.f[i][0]; int k=cand(v); if(k==0){int u=s.f[i-1].back(); if(!(st(u,v,A1)||st(u,v,B))) return true;}}
  }
  return false; }
// an open end with no neighbour left: the end of the row, or a contradiction
static bool settle(St&s){ for(size_t i=0;i<s.f.size();i++){ bool L=i+1==s.f.size(); int v=s.f[i].back(),k=0,a,b; for(int q=0;q<4;q++){int u=M(v+nbs[q]); if(!inF(s,u,a,b)) k++; else if(a==(int)i+1&&b==0) k++;}
    if(L){ if(k==0) s.term=true; } else if(k==0) return false;
    if(i>0){ v=s.f[i][0]; k=0; for(int q=0;q<4;q++){int u=M(v+nbs[q]); if(!inF(s,u,a,b)) k++; else if(a==(int)i-1&&b==(int)s.f[a].size()-1) k++;} if(k==0) return false; } } return true; }
static vector<St> expand(const St&s,Q z){ vector<St> R; auto add=[&](St&t){ if(settle(t)&&!dead(t)) R.push_back(t); }; int F=s.f.size();
  if(z.type==0){ for(int i=1;i<=F;i++){ if(i==F&&s.term) break; St t=s; t.f.insert(t.f.begin()+i,V{z.v}); add(t);} return R; }
  int i,j; inF(s,z.v,i,j);
  if(z.type==1){ if(i==0||j!=0) return {}; int v=z.v; for(int q=0;q<4;q++){int u=M(v+nbs[q]),a,b; if(inF(s,u,a,b)){ if(a==i-1&&b==(int)s.f[a].size()-1){St t=s; t.f[a].insert(t.f[a].end(),t.f[i].begin(),t.f[i].end()); t.f.erase(t.f.begin()+i); add(t);} } else {St t=s; t.f[i].insert(t.f[i].begin(),u); add(t);} } return R; }
  int v=z.v; if(i==F-1){ if(!s.term){St t=s; t.term=true; add(t);} }
  for(int q=0;q<4;q++){int u=M(v+nbs[q]),a,b; if(inF(s,u,a,b)){ if(a==i+1&&b==0){St t=s; t.f[i].insert(t.f[i].end(),t.f[a].begin(),t.f[a].end()); t.f.erase(t.f.begin()+a); add(t);} } else {St t=s; t.f[i].push_back(u); add(t);} } return R; }
static string str(const St&s){ string r; for(auto&g:s.f){ r+="["; for(int v:g) r+=to_string(v)+" "; r.back()=']'; r+=" ";} if(s.term) r+="END"; return r; }
static void go(const St&s,int d){ nodes++; maxd=max(maxd,d); need.clear(); vector<V> p=s.f; usedS=false; mv.clear(); if(strat(s,p,0,0,INT_MAX)){ if(out){fprintf(out,"%s|W",str(s).c_str()); for(auto&m:mv)fprintf(out," %s",m.c_str()); fputs("\n",out);} leaves++; if(usedS) spir++; return;}
  // also ask about the notes near the start and the open ends there
  for(int v0=max(LO,-RAD);v0<=RAD;v0++){int v=M(v0);int i,j; if(!inF(s,v,i,j)) need[{0,v}]+=EX; else {int L=s.f[i].size(); if(j==0&&i>0) need[{1,v}]+=EX; if(j==L-1&&!(s.term&&i+1==(int)s.f.size())) need[{2,v}]+=EX;}}
  if(d>=LIM){opens++; if(openS.size()<4000) openS[str(s)]++; return;}
  vector<pair<double,Q>> c; for(auto&z:need) if(z.first.v>=LO) c.push_back({z.second,z.first}); sort(c.begin(),c.end(),[](auto&a,auto&b){return a.first>b.first;});
  // among the best few, the one with the fewest children not won at once
  Q best{-1,0}; double bs=1e9; vector<St> bc; int tried=0; for(auto&z:c){ int i,j; if(z.second.type&&!inF(s,z.second.v,i,j)) continue; if(z.second.type==1&&(i==0||j!=0)) continue; if(z.second.type==2&&(j!=(int)s.f[i].size()-1||(s.term&&i==(int)s.f.size()-1))) continue;
      vector<St> R=expand(s,z.second); int bad=0; for(auto&t:R){ map<Q,double> sv; swap(sv,need); vector<V> q=t.f; if(!strat(t,q,0,0,INT_MAX)) bad++; swap(sv,need);} double sc=(bad+0.02)*(1+DW*(MD?min(z.second.v,MD-z.second.v):abs(z.second.v)))/(0.3+pow(z.first,PW)); if(R.empty()) sc=-2; if(sc<bs){bs=sc;best=z.second;bc=R;} if(++tried>=10||bad==0) break; }
  if(best.type<0){opens++; openS["NOQ "+str(s)]++; return;}
  if(out) fprintf(out,"%s|Q %d %d\n",str(s).c_str(),best.type,best.v);
  for(auto&t:bc) go(t,d+1); }

int main(int ac,char**av){
  if(ac<5){ puts("rail other K first-steps [depth] [open cases shown]; see the header"); return 1; }
  A1=atoi(av[1]); B=atoi(av[2]); K=atoi(av[3]); LIM=ac>5?atoi(av[5]):26; int show=ac>6?atoi(av[6]):0;
  int z[4]={A1,-A1,B,-B}; copy(z,z+4,nbs); DW=0.1; SLIDE=A1==1&&B==3; if(getenv("MOD")) MD=atoi(getenv("MOD")); if(getenv("OUT")) out=fopen(getenv("OUT"),"w");
  stringstream ss(av[4]); string g; while(getline(ss,g,',')){ St s; s.f.push_back({0,atoi(g.c_str())}); if(!settle(s)||dead(s)) {puts("dead root");continue;}
    nodes=leaves=opens=spir=0; maxd=maxst=0; openS.clear(); go(s,0);
    printf("first step %s: K %d nodes %ld closed %ld (by a slide %ld) open %ld depth %d backbites at most %d\n",g.c_str(),K,nodes,leaves,spir,opens,maxd,maxst);
    int c=0; for(auto&o:openS){ if(c++>=show) break; printf("     %s\n",o.first.c_str()); } } }
