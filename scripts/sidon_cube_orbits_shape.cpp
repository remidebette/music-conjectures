// Sets {0} u 2(T* \ C) u 5C u U_{i<k} sigma^i(xi C u), u = 1 + 2 xi^a + 4 xi^b, C the cubes, in GR(8,k), k even:
// lists the (a,b) for which the set is Sidon in the sense of Babai and Sos (-1 = digit zero).
// Usage: python3 scripts/sidon_teichmuller_table.py K > TK.txt ; g++ -O2 -o shape scripts/sidon_cube_orbits_shape.cpp ; ./shape TK.txt PART NPARTS
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int K; u64 EV,OD,MASK; static inline u64 add(u64 a,u64 b){return ((((a&EV)+(b&EV))&EV)|(((a&OD)+(b&OD))&OD))&MASK;}
vector<u64> Pb,Db; 
static inline bool get(vector<u64>&B,u64 s){return B[s>>6]>>(s&63)&1;} static inline void st(vector<u64>&B,u64 s){B[s>>6]|=1ULL<<(s&63);} static inline void cl(vector<u64>&B,u64 s){B[s>>6]&=~(1ULL<<(s&63));}
vector<u64> S; vector<u64> logP,logD;
bool ins(u64 x,bool log){ u64 d=add(x,x); if(get(Pb,d))return false; size_t i=0; bool ok=true;
  for(;i<S.size();i++){u64 s=add(x,S[i]); if(get(Pb,s)||get(Db,s)){ok=false;break;} st(Pb,s); if(log)logP.push_back(s);}
  if(!ok){ if(!log){fprintf(stderr,"fixed part fails\n");exit(1);} return false; }   // marks are cleared by the caller through the log
  if(!get(Db,d)){st(Db,d); if(log)logD.push_back(d);} S.push_back(x); return true; }
int main(int argc,char**argv){ ifstream f(argv[1]); f>>K; int q1=(1<<K)-1; vector<u64> T(q1); for(auto&t:T)f>>t; int part=atoi(argv[2]),np=atoi(argv[3]);
  for(int i=0;i<K;i++){ if(i%2==0)EV|=7ULL<<(3*i); else OD|=7ULL<<(3*i);} MASK=(1ULL<<(3*K))-1; Pb.assign((1ULL<<(3*K))/64+1,0); Db=Pb;
  auto tw=[&](u64 x){return add(x,x);}; ins(0,false);
  for(int j=0;j<q1;j++){ if(j%3)ins(tw(T[j]),false); else ins(add(T[j],tw(tw(T[j]))),false); }
  size_t base=S.size(); fprintf(stderr,"fixed part %zu\n",base);
  auto Tm=[&](long e){return e<0?0ULL:T[e%q1];};
  int cnt=0; for(int a=-1;a<q1;a++){ if(a>=0){ long m=a,x=a; for(int i=0;i<K/2;i++){x=(x*4)%q1; m=min(m,x);} if(m!=a)continue; }
    if((cnt++%np)!=part)continue;   // u and its images by the square of the Frobenius map give the same set
    fprintf(stderr,"a=%d\n",a);
    for(int b=-1;b<q1;b++){ bool ok=true;
      long pa=a,pb=b,p=1;
      for(int i=0;i<K&&ok;i++){ for(int j=0;j<q1/3&&ok;j++){ long e=(p*(3*j+1))%q1; u64 x=add(T[e],add(tw(a<0?0:T[(e+pa)%q1]),tw(tw(b<0?0:T[(e+pb)%q1])))); if(!ins(x,true))ok=false; }
        p=(p*2)%q1; if(a>=0)pa=(pa*2)%q1; if(b>=0)pb=(pb*2)%q1; }
      if(ok){printf("%d %d size %zu\n",a,b,S.size()); fflush(stdout);}
      for(u64 s:logP)cl(Pb,s); for(u64 s:logD)cl(Db,s); logP.clear(); logD.clear(); S.resize(base); } }
}
