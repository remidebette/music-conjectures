// Two steps on n notes, n large (or n = MOD): a tree of cases in which a few backbites lower the number of jumps of a row,
// with induction. Search, not proof: scripts/backbite_induction.py checks its trees, and for steps 1 and 3, 1 and 4, 2 and 3 the
// Lean kernel does (scripts/backbite_tree_cert.py, MusicConjectures/Paths/BackbiteTree.lean).
//
// Build:  g++ -O2 -std=c++17 -o out/backbite_induction scripts/backbite_induction.cpp
// Use:    rail, other step, most backbites, first step, depth, open cases shown; OUT=file writes the tree
//         MARKS=-1,-5 OUT=out/a1.txt out/backbite_induction 1 4 6 1 40 2               steps 1 and 4, first step 1
//         WIN=r MARKS=-1 OUT=out/a4.txt out/backbite_induction 1 4 6 4 40 2            first step 4, those of first step 1 known
//         MARKS=-1,-2 OUT=out/b3.txt out/backbite_induction 2 3 6 3 40 2               steps 2 and 3, first step 3
//         RES=2 WIN=j MARKS=-1,-2 OUT=out/b2.txt out/backbite_induction 2 3 6 2 40 2   first step 2, up to turn-backs
//         EN=3 RES=1 WIN=j OUT=out/b2p.txt out/backbite_induction 2 3 6 2 40 2         the same, last note 3 (then EN=-3)
//
// A case is closed when backbites take a jump away; or make no more jumps than they take away, and then the ends of the row
// are a rail apart; or its first step is of the kind already settled (WIN=r a rail, WIN=j a jump); or, by induction, the row
// begins as the first one did, in either direction, with a smaller measure: what is left of the row after the first note of
// MARKS, then after the second (notes counted from the first note of the row, in the direction of its first step); or, with
// RES, there is a turn-back at the cut (RES=1: the row itself is one; RES=2: after backbites). EN gives the last note.
//
// FAR=1 EN=1000: the two ends are far apart, and the search looks near both. Then the induction may also use moves of the last
// end: the new row has more notes before its mark, counted with the unknown stretches (these trees have no Lean check yet).
//         FAR=1 EN=1000 WIN=r MARKS=-1,-2 out/backbite_induction 2 3 5 3 34 2          steps 2 and 3, first step 3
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
static int LO=-1000000;
static bool strat1(const St&s, vector<V>&p,int delta,int d,int last,bool flip);
static vector<string> mv; static FILE*out=nullptr;
static long backs=0; static bool usedB; static int WINK=0; static bool usedK; static long kinds=0; static string str(const St&s);
static int FAR=0,RES=0; static const vector<vector<V>> TB={{{0,2},{-4,-2,-5,-7},{-1,-3}},{{0,2},{-7,-5,-2,-4},{-1,-3}},{{0,2},{-4,-2,1,-1},{5,3}},{{0,2},{-1,1,-2,-4},{5,3}}};
// what is known of the row p excludes every turn-back at its cut
static bool noTurn(const vector<V>&p,bool term){ map<int,int> nx,pr; set<int> in; for(auto&g:p) for(size_t j=0;j<g.size();j++){ in.insert(g[j]); if(j){pr[g[j]]=g[j-1];nx[g[j-1]]=g[j];} } if(term) nx[p.back().back()]=1<<28; int x=p[0][0]; pr[x]=1<<28;
  for(auto&A:TB) for(int e=1;e>=-1;e-=2){ bool con=false; for(auto&g:A) for(size_t j=1;j<g.size();j++){ int u=M(x+e*g[j-1]),w=M(x+e*g[j]); if((nx.count(u)&&nx[u]!=w)||(pr.count(w)&&pr[w]!=u)) con=true; } int t=M(x+e*A.back().back()); if((nx.count(t)&&nx[t]!=1<<28)||(term&&p.back().back()!=t)) con=true; if(!con) return false; } return true; }
static V MK; static int FS=0; // the marks, in order of importance; the root's first step
static bool back(const St&s,const vector<V>&p,bool term){ if(p[0].size()<2) return false; int x=p[0][0],y=p[0][1],e; if(M(y-x)==M(FS)) e=1; else if(M(x-y)==M(FS)) e=-1; else return false;
  if(RES==1&&!noTurn(p,term)) return false;
  const int G=1<<28; vector<int> fs,fp; for(auto&g:s.f){for(int v:g)fs.push_back(v);fs.push_back(G);} for(auto&g:p){for(int v:g)fp.push_back(v);fp.push_back(G);}
  size_t cs=0; while(cs<fs.size()&&cs<fp.size()&&fs[fs.size()-1-cs]==fp[fp.size()-1-cs]) cs++;
  map<int,int> ps; for(size_t i=0;i<fs.size();i++) if(fs[i]!=G) ps[fs[i]]=i; int far=fs.size()-cs;
  for(int m:MK){ int u=M(m),w=M(x+e*m); if(!ps.count(w)) return false; if(ps[w]<far) return false; if(w==u) continue; if(!ps.count(u)) return false; return ps[w]>ps[u]; }
  return false; }
// notes before v in the row p: known ones, and the gaps of s (named by the two notes around them)
static bool before(const vector<V>&p,int v,int&k,set<pair<int,int>>&g){ k=0; g.clear(); for(size_t i=0;i<p.size();i++){ for(int u:p[i]){ if(u==v) return true; k++; } if(i+1<p.size()) g.insert(minmax(p[i].back(),p[i+1][0])); } return false; }
static bool back2(const St&s,const vector<V>&p){ if(p[0].size()<2) return false; int x=p[0][0],y=p[0][1],e; if(M(y-x)==M(FS)) e=1; else if(M(x-y)==M(FS)) e=-1; else return false;
  for(int m:MK){ int ku,kw; set<pair<int,int>> gu,gw; if(!before(s.f,M(m),ku,gu)||!before(p,M(x+e*m),kw,gw)) return false; if(!includes(gw.begin(),gw.end(),gu.begin(),gu.end())) return false; if(kw>ku) return true; if(kw<ku||gu!=gw) return false; }
  return false; }
static long turns=0; static bool usedT;
// the whole row, closed by a jump, has a turn-back at the cut (steps 2 and 3)
static bool turnback(const St&s){ if(!s.term) return false; const auto&P=TB;
  map<int,int> pp; int i=0; for(auto&g:s.f){for(int v:g)pp[v]=i++;i++;} int x=s.f[0][0]; int n=i-2;
  for(auto&A:P) for(int e=1;e>=-1;e-=2){ bool ok=true; int prev=-1; for(auto&g:A) for(size_t j=0;ok&&j<g.size();j++){ auto it=pp.find(M(x+e*g[j])); if(it==pp.end()||it->second<=prev||(j&&it->second!=prev+1)) {ok=false;break;} prev=it->second; } if(ok&&prev==n) return true; } return false; }
static bool turnseg(const vector<V>&p,bool term){ St t; t.f=p; t.term=term; return turnback(t); }
static bool strat(const St&s, vector<V>&p,int delta,int d,int last){ if(RES&&delta<=0&&(d==0||RES==2)&&turnseg(p,s.term)){usedT=true;return true;} if(strat1(s,p,delta,d,last,false)) return true; if(!s.term||d==K) return false;
  vector<V> r(p.rbegin(),p.rend()); for(auto&g:r) reverse(g.begin(),g.end()); mv.push_back("F"); if(strat1(s,r,delta,d,INT_MAX,true)) return true; mv.pop_back(); return false; }
static bool strat1(const St&s, vector<V>&p,int delta,int d,int last,bool flip){ // p: segments of the current row, first vertex known
  if(delta<0) return true;
  // rows whose first step is of the kind already proved (env WIN=rail or jump), read from this end
  if(delta<=0&&WINK&&p[0].size()>1&&rail(p[0][0],p[0][1])==(WINK==1)){usedK=true;return true;}
  if(delta<=0&&d>0&&!MK.empty()&&(FAR?back2(s,p):find(mv.begin(),mv.end(),string("F"))==mv.end()&&back(s,p,s.term))){usedB=true;return true;}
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
static void go(const St&s,int d){ nodes++; maxd=max(maxd,d); need.clear(); vector<V> p=s.f; usedB=false; usedK=false; usedT=false; mv.clear(); if(strat(s,p,0,0,INT_MAX)){ if(out){fprintf(out,"%s|W",str(s).c_str()); for(auto&m:mv)fprintf(out," %s",m.c_str()); fputs("\n",out);} leaves++; if(usedB) backs++; if(usedT) turns++; if(usedK) kinds++; return;}
  // also ask about the notes near the start and the open ends there
  for(int w0=0;w0<(FAR?2:1);w0++) for(int v0=max(LO,-RAD);v0<=RAD;v0++){int v=M(v0+w0*FAR);int i,j; if(!inF(s,v,i,j)) need[{0,v}]+=EX; else {int L=s.f[i].size(); if(j==0&&i>0) need[{1,v}]+=EX; if(j==L-1&&!(s.term&&i+1==(int)s.f.size())) need[{2,v}]+=EX;}}
  if(d>=LIM){opens++; if(openS.size()<4000) openS[str(s)]++; return;}
  vector<pair<double,Q>> c; for(auto&z:need) if(z.first.v>=LO) c.push_back({z.second,z.first}); sort(c.begin(),c.end(),[](auto&a,auto&b){return a.first>b.first;});
  // among the best few, the one with the fewest children not won at once
  Q best{-1,0}; double bs=1e9; vector<St> bc; int tried=0; for(auto&z:c){ int i,j; if(z.second.type&&!inF(s,z.second.v,i,j)) continue; if(z.second.type==1&&(i==0||j!=0)) continue; if(z.second.type==2&&(j!=(int)s.f[i].size()-1||(s.term&&i==(int)s.f.size()-1))) continue;
      vector<St> R=expand(s,z.second); int bad=0; for(auto&t:R){ map<Q,double> sv; swap(sv,need); vector<V> q=t.f; if(!strat(t,q,0,0,INT_MAX)) bad++; swap(sv,need);} double sc=(bad+0.02)*(1+DW*(FAR?min(abs(z.second.v),abs(z.second.v-FAR)):MD?min(z.second.v,MD-z.second.v):abs(z.second.v)))/(0.3+pow(z.first,PW)); if(R.empty()) sc=-2; if(sc<bs){bs=sc;best=z.second;bc=R;} if(++tried>=10||bad==0) break; }
  if(best.type<0){opens++; openS["NOQ "+str(s)]++; return;}
  if(out) fprintf(out,"%s|Q %d %d\n",str(s).c_str(),best.type,best.v);
  for(auto&t:bc) go(t,d+1); }

int main(int ac,char**av){
  if(ac<5){ puts("rail other K first-steps [depth] [open cases shown]; see the header"); return 1; }
  A1=atoi(av[1]); B=atoi(av[2]); K=atoi(av[3]); LIM=ac>5?atoi(av[5]):26; int show=ac>6?atoi(av[6]):0;
  int z[4]={A1,-A1,B,-B}; copy(z,z+4,nbs); DW=0.1; if(getenv("RES")) RES=atoi(getenv("RES")); int EN=getenv("EN")?atoi(getenv("EN")):0; if(getenv("FAR")) FAR=EN; if(getenv("WIN")) WINK=getenv("WIN")[0]=='r'?1:2; if(getenv("MOD")) MD=atoi(getenv("MOD")); if(getenv("OUT")) out=fopen(getenv("OUT"),"w");
  if(getenv("MARKS")){stringstream q(getenv("MARKS")); string h; while(getline(q,h,',')) MK.push_back(atoi(h.c_str()));}
  stringstream ss(av[4]); string g; while(getline(ss,g,',')){ St s; FS=atoi(g.c_str()); s.f.push_back({0,FS}); if(EN){s.f.push_back({M(EN)});s.term=true;} if(!settle(s)||dead(s)) {puts("dead root");continue;}
    nodes=leaves=opens=backs=kinds=turns=0; maxd=maxst=0; openS.clear(); go(s,0);
    printf("first step %s: K %d nodes %ld closed %ld (by induction %ld, by the other kind %ld, turn-backs %ld) open %ld depth %d backbites at most %d\n",g.c_str(),K,nodes,leaves,backs,kinds,turns,opens,maxd,maxst);
    int c=0; for(auto&o:openS){ if(c++>=show) break; printf("     %s\n",o.first.c_str()); } } }
