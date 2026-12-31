// Second complete search for Sidon sets (in the sense of Babai and Sos) of G = (Z/8)^3 with a given list
// of class sizes modulo 2G, containing 0, e1, e2, e3. It was written apart from
// `scripts/sidon_cube_class_search.cpp`, from the mathematical description only (the lists of class
// sizes, their orbits and the normal form: `notes/problems/green31-above-cube-root.md`), to check its
// answer; the two share no code, and the set encoding, the update and the choice of cases differ.
//
//   g++ -O3 -march=native -o sidon_cube_class_search2 scripts/sidon_cube_class_search2.cpp
//       (the processor must have AVX-512 with VBMI2, VPOPCNTDQ and GFNI)
//   sidon_cube_class_search2 count m_0 .. m_7 [print]    all the sets with this list (RULE=0..4 in the
//       environment chooses the class to branch on); with a ninth argument, prints them
//   sidon_cube_class_search2 est DIVES < lists           estimate of the tree by random dives (Knuth,
//       Estimating the efficiency of backtrack programs, Math. Comp. 29 (1975) 121-136)
//   sidon_cube_class_search2 run PLAN RESULTS SECONDS WORKERS
//       the cases of PLAN (`scripts/sidon_cube_class_search2_plan.txt`: id, rule, depth, block,
//       estimate, list) cut in pieces, a piece being `block` partial sets of `depth` elements beyond the
//       four fixed ones; each finished piece is one line appended to RESULTS, so the run can be stopped
//       and started again; it ends with "cases finished X of 46; pieces Y of Z; nodes N; sets found F".
//       `scripts/sidon_cube_class_search2_22.tsv` holds the totals of each case for 22 elements.
//
// Class of x: c = (x0 mod 2) + 2 (x1 mod 2) + 4 (x2 mod 2); elements are printed as x0 + 8 x1 + 64 x2.
// Encoding: element x -> word c, bit (x0>>1) + 4 (x1>>1) + 16 (x2>>1); a subset of G is one 512-bit
// register with one 64-bit word per class.
// State for the current set P:  F = elements that may still be added,  D = P-P without 0,
// N = -P, S = P+P.  z is forbidden iff z in P+P-P, or 2z = a+b with a!=b in P (2z=2a is allowed).
// Adding p: D' = D u (P-p) u (p-P); the new part of P+P-P is (p+D') u (S-p).
// At each node one class is chosen (rule 0: smallest f-k, with f allowed and k needed elements; 1: f/k;
// 2: (f-k+1)/k; 3: binomial(f,k); 4: f-2.5k); the branches are its smallest missing element; a branch
// is cut when a class has fewer allowed elements than it needs. "nodes" are elements added.
#include <immintrin.h>
#include <cstdint>
#include <cmath>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <set>
#include <random>
#include <algorithm>
#include <unistd.h>
#include <fcntl.h>
#include <time.h>
#include <sys/time.h>
#include <signal.h>
#include <sys/prctl.h>
#include <atomic>
#include <map>
#include <sys/mman.h>
#include <sys/wait.h>
#pragma GCC target("avx512f,avx512bw,avx512vl,avx512vbmi2,avx512vpopcntdq,gfni")
using std::vector; using std::string;
typedef __m512i V; typedef uint64_t u64; typedef uint32_t u32;

static int enc(int x0,int x1,int x2){ // to word*64+bit
  x0&=7;x1&=7;x2&=7;
  return ((x0&1)|(x1&1)<<1|(x2&1)<<2)*64+((x0>>1)|(x1>>1)<<2|(x2>>1)<<4);
}
static void dec(int e,int*x){ int c=e>>6,b=e&63; x[0]=(c&1)|(b&3)<<1; x[1]=(c>>1&1)|(b>>2&3)<<1; x[2]=(c>>2&1)|(b>>4&3)<<1; }
static int plain(int e){int x[3];dec(e,x);return x[0]+8*x[1]+64*x[2];}

// translation by t: permute words, then rotate each word in the three Z/4 coordinates
struct alignas(64) Tr { V perm,r2,r1,r0; };
static Tr T[512]; static V ONE[512]; static int NEG[512];
static uint8_t MIDC[512][64]; static u64 MIDM[512][64]; // q in the class of p: solutions of 2z=p+q

static inline V shift(V a,int t){
  const Tr&k=T[t];
  a=_mm512_permutexvar_epi64(k.perm,a);
  a=_mm512_rolv_epi64(a,k.r2);
  a=_mm512_shldv_epi16(a,a,k.r1);
  return _mm512_gf2p8affine_epi64_epi8(a,k.r0,0);
}
static void tables(){
  for(int t=0;t<512;t++){
    int x[3];dec(t,x);
    alignas(64) u64 pm[8],r2[8],r0[8]; alignas(64) uint16_t r1[32];
    for(int c=0;c<8;c++){ // target class c, source class c^cls(t)
      int s=c^(t>>6), k[3];
      for(int i=0;i<3;i++) k[i]=(x[i]+(s>>i&1)-(c>>i&1))/2&3; // y=(2b'+s_i)+x_i = 2(b'+k)+c_i
      pm[c]=s; r2[c]=16*k[2]; for(int j=0;j<4;j++) r1[4*c+j]=4*k[1];
      u64 m=0; // gf2 matrix: output bit i = parity(row[7-i] & byte); rotate both nibbles left by k0
      for(int i=0;i<8;i++){ int src=(i&4)|((i-k[0])&3); m|=(u64)(1u<<src)<<(8*(7-i)); }
      r0[c]=m;
    }
    T[t].perm=_mm512_load_si512(pm);T[t].r2=_mm512_load_si512(r2);T[t].r1=_mm512_load_si512(r1);T[t].r0=_mm512_load_si512(r0);
    alignas(64) u64 o[8]={0}; o[t>>6]=1ull<<(t&63); ONE[t]=_mm512_load_si512(o);
    NEG[t]=enc(-x[0],-x[1],-x[2]);
  }
  for(int p=0;p<512;p++)for(int b=0;b<64;b++){
    int q=(p&~63)|b,x[3],y[3];dec(p,x);dec(q,y); u64 m=0;int cl=0;
    for(int z=0;z<512;z++){int w[3];dec(z,w); bool ok=true; for(int i=0;i<3;i++) if((2*w[i]-x[i]-y[i])&7) ok=false; if(ok){cl=z>>6;m|=1ull<<(z&63);} }
    MIDC[p][b]=cl; MIDM[p][b]=m;
  }
}
static void put(V v,u64*o){_mm512_store_si512(o,v);}
static bool selftest_shift(){ // translation against coordinates, all 512 x 512
  for(int t=0;t<512;t++)for(int e=0;e<512;e++){int x[3],y[3];dec(t,x);dec(e,y);
    if(_mm512_cmpneq_epi64_mask(shift(ONE[e],t),ONE[enc(x[0]+y[0],x[1]+y[1],x[2]+y[2])]))return false;}
  return true;}

struct alignas(64) St { V F,D,P,N,S; u64 Pw[8]; };
static inline void add(const St&a,St&b,int p){ // b = a + p ; p removed from F, no ordering
  int n=NEG[p]; int c=p>>6;
  V Pm=shift(a.P,n), mP=shift(a.N,p);
  V D=_mm512_or_si512(a.D,_mm512_or_si512(Pm,mP));
  V bad=_mm512_or_si512(shift(D,p),shift(a.S,n));
  V F=_mm512_andnot_si512(_mm512_or_si512(bad,ONE[p]),a.F);
  b.D=D; b.P=_mm512_or_si512(a.P,ONE[p]); b.N=_mm512_or_si512(a.N,ONE[n]);
  V P2=shift(b.P,p); b.S=_mm512_or_si512(a.S,P2);
  memcpy(b.Pw,a.Pw,64);
  if(u64 w=a.Pw[c]){
    alignas(64) u64 m[8]={0};
    do{int q=__builtin_ctzll(w);w&=w-1;m[MIDC[p][q]]|=MIDM[p][q];}while(w);
    F=_mm512_andnot_si512(_mm512_load_si512(m),F);
  }
  b.Pw[c]|=1ull<<(p&63); b.F=F;
}

static int RULE=0;
static volatile sig_atomic_t STOP=0; static void onstop(int){STOP=1;}
struct Search {
  St st[40]; alignas(64) u64 need[8]; int rem; u64 nodes=0,sets=0; vector<vector<int>> found;
  bool ok=true;
  bool init(const int*m){
    St z; z.F=_mm512_set1_epi64(-1); z.D=z.P=z.N=z.S=_mm512_setzero_si512(); memset(z.Pw,0,64);
    int f[4]={enc(0,0,0),enc(1,0,0),enc(0,1,0),enc(0,0,1)};
    rem=0; for(int c=0;c<8;c++){need[c]=m[c];rem+=m[c];}
    for(int i=0;i<4;i++){ if(!need[f[i]>>6])return false; need[f[i]>>6]--;rem--; St w; add(z,w,f[i]); z=w; }
    // classes that need nothing more hold no free elements
    alignas(64) u64 k[8]; for(int c=0;c<8;c++)k[c]=need[c]?~0ull:0; z.F=_mm512_and_si512(z.F,_mm512_load_si512(k));
    st[0]=z; return feasible(z);
  }
  inline bool feasible(const St&s){ return !_mm512_cmplt_epu64_mask(_mm512_popcnt_epi64(s.F),_mm512_load_si512(need)); }
  // class to branch on: a class with open need, smallest score
  inline int pick(const St&s,u64*w){
    alignas(64) u64 cnt[8]; put(s.F,w); put(_mm512_popcnt_epi64(s.F),cnt);
    int best=-1; double bs=1e300;
    for(int c=0;c<8;c++) if(need[c]){
      double v; int f=cnt[c],k=need[c];
      switch(RULE){ case 0: v=f-k; break; case 1: v=(double)f/k; break; case 2: v=(double)(f-k+1)/ (k); break;
        case 3: {v=1;for(int i=0;i<k;i++)v*=(double)(f-i)/(i+1);} break; default: v=f-k-1.5*k; }
      if(v<bs){bs=v;best=c;}
    }
    return best;
  }
  void record(int d,int z){ // set = st[d].P + z
    vector<int> s; for(int c=0;c<8;c++){u64 w=st[d].Pw[c];while(w){s.push_back(plain(c*64+__builtin_ctzll(w)));w&=w-1;}}
    if(z>=0)s.push_back(plain(z)); std::sort(s.begin(),s.end()); found.push_back(s);
  }
  static inline V above(V F,int p,bool last){ // drop from the class of p everything <= p (all, if class complete)
    alignas(64) u64 m[8]; for(int i=0;i<8;i++)m[i]=~0ull; int b=p&63;
    m[p>>6]= last||b==63?0:(~0ull<<(b+1)); return _mm512_and_si512(F,_mm512_load_si512(m)); }
  void rec(int d){
    St&s=st[d];
    if(rem==0){sets++;record(d,-1);return;}
    alignas(64) u64 w[8]; int c=pick(s,w); u64 f=w[c];
    if(rem==1){ sets+=__builtin_popcountll(f); while(f){record(d,c*64+__builtin_ctzll(f));f&=f-1;} return; }
    int k=need[c]; int n=__builtin_popcountll(f)-k+1; // smallest remaining element of the class
    need[c]--;rem--;
    while(n-->0){
      int p=c*64+__builtin_ctzll(f); f&=f-1; nodes++;
      add(s,st[d+1],p); st[d+1].F=above(st[d+1].F,p,k==1);
      if(feasible(st[d+1])) rec(d+1);
      if(STOP) break; // the caller discards the unfinished piece
    }
    need[c]++;rem++;
  }
  // prefixes: all surviving nodes at depth L (or complete sets above it)
  void prefixes(int d,int L,vector<int>&cur,vector<vector<int>>&out){
    if(d==L||rem<=1){out.push_back(cur);return;}
    St&s=st[d]; alignas(64) u64 w[8]; int c=pick(s,w); u64 f=w[c]; int k=need[c],n=__builtin_popcountll(f)-k+1;
    need[c]--;rem--;
    while(n-->0){ int p=c*64+__builtin_ctzll(f); f&=f-1; nodes++;
      add(s,st[d+1],p); st[d+1].F=above(st[d+1].F,p,k==1);
      if(feasible(st[d+1])){cur.push_back(p);prefixes(d+1,L,cur,out);cur.pop_back();} }
    need[c]++;rem++;
  }
  void run_prefix(const vector<int>&pre){
    int d=0; for(int p:pre){int c=p>>6;need[c]--;rem--; add(st[d],st[d+1],p); st[d+1].F=above(st[d+1].F,p,need[c]==0); d++;}
    rec(d); for(int p:pre){need[p>>6]++;rem++;}
  }
  template<class R> double dive(R&rng){ // Knuth estimate, choosing among surviving children
    double tot=0,wt=1; int d=0; vector<int> used; vector<int> sv;
    while(rem>1){ St&s=st[d]; alignas(64) u64 w[8]; int c=pick(s,w); u64 f=w[c]; int k=need[c],n=__builtin_popcountll(f)-k+1;
      tot+=wt*n; need[c]--;rem--;used.push_back(c); sv.clear();
      while(n-->0){int p=c*64+__builtin_ctzll(f);f&=f-1; add(s,st[d+1],p); st[d+1].F=above(st[d+1].F,p,k==1); if(feasible(st[d+1]))sv.push_back(p);}
      if(sv.empty())break; int p=sv[rng()%sv.size()]; wt*=sv.size(); add(s,st[d+1],p); st[d+1].F=above(st[d+1].F,p,k==1); d++; }
    for(int c:used){need[c]++;rem++;} return tot;
  }
};
static double now(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}

// ---------- plan: "id rule depth block est  m0..m7" ; piece = block of consecutive depth-`depth` prefixes
struct Case{int id,rule,depth,block;double est;int m[8];};
static vector<Case> readplan(const char*f){
  vector<Case> v; FILE*h=fopen(f,"r"); if(!h){perror(f);exit(2);} char l[500];
  while(fgets(l,500,h)){ if(*l=='#')continue; Case c; if(sscanf(l,"%d %d %d %d %lf %d %d %d %d %d %d %d %d",&c.id,&c.rule,&c.depth,&c.block,&c.est,c.m,c.m+1,c.m+2,c.m+3,c.m+4,c.m+5,c.m+6,c.m+7)==13)v.push_back(c);} fclose(h);return v;}
static string mstr(const int*m){char b[80];sprintf(b,"%d,%d,%d,%d,%d,%d,%d,%d",m[0],m[1],m[2],m[3],m[4],m[5],m[6],m[7]);return b;}

static string key(const Case&c,size_t npre,int npc){char b[200];sprintf(b,"case %d rule %d depth %d block %d list %s prefixes %zu pieces %d",c.id,c.rule,c.depth,c.block,mstr(c.m).c_str(),npre,npc);return b;}
// run PLAN RESULTS SECONDS WORKERS
static int run(const char*pf,const char*rf,double secs,int nw){
  double t0=now(); vector<Case> C=readplan(pf); static Search S; int nc=C.size();
  vector<vector<vector<int>>> pre(nc); vector<int> npc(nc); vector<string> K(nc); std::map<string,int> byKey; size_t Z=0;
  for(int i=0;i<nc;i++){ RULE=C[i].rule; vector<int> cur; if(S.init(C[i].m)) S.prefixes(0,C[i].depth,cur,pre[i]);
    npc[i]=(pre[i].size()+C[i].block-1)/C[i].block; if(!npc[i])npc[i]=1; Z+=npc[i]; K[i]=key(C[i],pre[i].size(),npc[i]); byKey[K[i]]=i; }
  vector<vector<char>> done; u64 nodes,sets; vector<string> foundl;
  auto load=[&](){ done.assign(nc,{}); for(int i=0;i<nc;i++)done[i].assign(npc[i],0); nodes=sets=0; foundl.clear();
    FILE*h=fopen(rf,"r"); if(!h)return; char*l=0;size_t cap=0; ssize_t n;
    while((n=getline(&l,&cap,h))>0){ string s(l,n); // "<key> | piece nodes sets | set ; set ; | end"
      if(s.size()<7||s.substr(s.size()-6)!="| end\n")continue; size_t a=s.find(" | "); if(a==string::npos)continue;
      auto it=byKey.find(s.substr(0,a)); if(it==byKey.end())continue; int p;unsigned long long nn,ss;int off=0;
      if(sscanf(s.c_str()+a+3,"%d %llu %llu |%n",&p,&nn,&ss,&off)!=3||!off)continue; if(p<0||p>=npc[it->second]||done[it->second][p])continue;
      done[it->second][p]=1;nodes+=nn;sets+=ss; if(ss)foundl.push_back(s.substr(a+3+off,s.size()-6-(a+3+off))); }
    free(l); fclose(h); };
  load();
  int fd=open(rf,O_RDWR|O_CREAT|O_APPEND,0644); if(fd<0){perror(rf);return 2;}
  off_t sz=lseek(fd,0,SEEK_END); char lastc='\n'; if(sz>0&&pread(fd,&lastc,1,sz-1)==1&&lastc!='\n'&&write(fd,"\n",1)!=1)return 2; // close a torn line
  vector<std::pair<int,int>> todo; for(int i=0;i<nc;i++)for(int p=0;p<npc[i];p++)if(!done[i][p])todo.push_back({i,p});
  auto*next=(std::atomic<size_t>*)mmap(0,4096,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);
  struct sigaction sa{}; sa.sa_handler=onstop; sigaction(SIGTERM,&sa,0);sigaction(SIGINT,&sa,0);
  vector<pid_t> kids; pid_t me=getpid(); fflush(stdout);
  for(int w=0;w<nw;w++){ pid_t k=fork(); if(k<0){perror("fork");break;}
    if(k==0){ prctl(PR_SET_PDEATHSIG,SIGKILL); if(getppid()!=me)_exit(1);
      signal(SIGALRM,onstop); double left=secs-(now()-t0); if(left<=0)_exit(0); itimerval tv{}; tv.it_value.tv_sec=(long)left; tv.it_value.tv_usec=(long)((left-(long)left)*999998)+1; setitimer(ITIMER_REAL,&tv,0);
      int cur=-1;
      while(!STOP){ size_t j=next->fetch_add(1); if(j>=todo.size())break; auto [i,p]=todo[j]; if(i!=cur){RULE=C[i].rule;S.init(C[i].m);cur=i;}
        S.nodes=S.sets=0;S.found.clear();
        for(size_t q=(size_t)p*C[i].block;q<pre[i].size()&&q<(size_t)(p+1)*C[i].block&&!STOP;q++)S.run_prefix(pre[i][q]);
        if(STOP)break;
        string o=K[i]+" | "+std::to_string(p)+" "+std::to_string(S.nodes)+" "+std::to_string(S.sets)+" | ";
        for(auto&s:S.found){for(int x:s)o+=std::to_string(x)+" ";o+="; ";} o+="| end\n";
        if(write(fd,o.data(),o.size())!=(ssize_t)o.size()){perror("write");_exit(2);} }
      _exit(0); }
    kids.push_back(k); }
  bool bad=false; for(pid_t k:kids){int st; while(waitpid(k,&st,0)<0&&errno==EINTR) for(pid_t q:kids)kill(q,SIGTERM); if(!WIFEXITED(st)||WEXITSTATUS(st))bad=true;}
  if(bad)fprintf(stderr,"warning: a worker ended abnormally (its unfinished piece will be redone)\n");
  load(); size_t Y=0;int X=0; for(int i=0;i<nc;i++){size_t d=std::count(done[i].begin(),done[i].end(),1);Y+=d;X+=d==(size_t)npc[i];}
  printf("cases finished %d of %d; pieces %zu of %zu; nodes %llu; sets found %llu\n",X,nc,Y,Z,(unsigned long long)nodes,(unsigned long long)sets);
  for(auto&s:foundl)printf("SETS %s\n",s.c_str());
  return 0;
}

int main(int ac,char**av){
  tables(); if(!selftest_shift()){puts("translation self-test failed");return 1;}
  string mode=ac>1?av[1]:"";
  if(getenv("RULE"))RULE=atoi(getenv("RULE"));
  static Search S;
  if(mode=="count"){ // count m0..m7 [print]
    int m[8];for(int i=0;i<8;i++)m[i]=atoi(av[2+i]); double t=now(); if(S.init(m))S.rec(0); t=now()-t;
    printf("list %s sets %llu nodes %llu time %.3f rate %.3g\n",mstr(m).c_str(),(unsigned long long)S.sets,(unsigned long long)S.nodes,t,S.nodes/t);
    if(ac>10)for(auto&s:S.found){for(int x:s)printf("%d ",x);puts("");}
    return 0; }
  if(mode=="est"){ // stdin: lines "m0..m7"; arg: dives  -> "est relerr m.."
    int nd=atoi(av[2]); int m[8];
    while(scanf("%d %d %d %d %d %d %d %d",m,m+1,m+2,m+3,m+4,m+5,m+6,m+7)==8){
      std::mt19937_64 g(12345); double a=0,b=0; if(S.init(m))for(int i=0;i<nd;i++){double x=S.dive(g);a+=x;b+=x*x;} a/=nd;b/=nd;
      printf("%.4g %.3f %s\n",a,a>0?sqrt((b-a*a)/nd)/a:0,mstr(m).c_str()); fflush(stdout);} return 0; }
  if(mode=="count-prefixes"){ // stdin lines m0..m7 ; arg depth
    int L=atoi(av[2]),m[8]; while(scanf("%d %d %d %d %d %d %d %d",m,m+1,m+2,m+3,m+4,m+5,m+6,m+7)==8){vector<int>c;vector<vector<int>>o;if(S.init(m))S.prefixes(0,L,c,o);printf("%zu %s\n",o.size(),mstr(m).c_str());} return 0; }
  if(mode=="run"&&ac==6) return run(av[2],av[3],atof(av[4]),atoi(av[5]));
  puts("modes: run count est count-prefixes"); return 1;
}
