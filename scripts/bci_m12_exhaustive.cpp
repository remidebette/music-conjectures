// The cyclic step (M_12) of notes/problems/bci-4m-dihedral-step.md (Theorem C), for every pair.
//
// c = +1 on 12 points; c' runs over all 11! twelve-cycles, one for each class under the maps
// x -> u x + b of Z_12 and the choice of the generator of <c'>. For each, a breadth-first search over
// the whole orbit of the partition Orb(c'^4) (four blocks of 3) under <c, c'>, with no limit, looks for
// Orb(c^4). "fail" counts the pairs where it is not met: there (M_12) would be false.
// "weighted(cycles)" counts the twelve-cycles that the classes stand for; over all runs it is 11!.
//
// c'(0) = A can be taken in {1, 2, 3, 4, 6}; RES cuts the work by c'^2(0) mod 4 (-1: no cut).
//
// Build and run (all of it, about 3 minutes on 4 cores; without -P4 about 5 to 6 minutes):
//     g++ -O2 -o out/bci_m12 scripts/bci_m12_exhaustive.cpp
//     for a in 1 2 3 4 6; do for r in 0 1 2 3; do echo $a $r; done; done \
//       | xargs -P4 -L1 out/bci_m12
// Totals: 211012 classes, 39916800 = 11! cycles, 0 failures, largest orbit 15399 partitions.
// Written by the second referee of the note. An exhaustive computation, not checked in Lean.
#include <bits/stdc++.h>
using namespace std; typedef array<unsigned char,12> P; typedef unsigned long long U;
const int n=12;
static U part(const P&f){ // key of the partition into cycles of f
  int l[12];fill(l,l+12,-1);int k=0;for(int i=0;i<n;i++)if(l[i]<0){int y=i;do{l[y]=k;y=f[y];}while(y!=i);k++;}
  U r=0;for(int i=0;i<n;i++)r=r*4+l[i];return r;}
static U img(U key,const P&gi){int l[12];for(int i=n-1;i>=0;i--){l[i]=key&3;key>>=2;}int m[4]={-1,-1,-1,-1},k=0;U r=0;
  for(int i=0;i<n;i++){int a=l[gi[i]];if(m[a]<0)m[a]=k++;r=r*4+m[a];}return r;}
int main(int ac,char**av){
  if(ac<3){puts("usage: bci_m12 A RES   (A in 1 2 3 4 6, RES in 0..3 or -1)");return 1;}
  int A=atoi(av[1]);int part2=atoi(av[2]);
  P c;for(int i=0;i<n;i++)c[i]=(i+1)%n; int un[4]={1,5,7,11};
  P c4;for(int i=0;i<n;i++)c4[i]=(i+4)%n;U target=part(c4);
  vector<int>a(11);iota(a.begin(),a.end(),1); long long tot=0,reps=0,ok=0,fail=0,triv=0;long long weighted=0;size_t mx=0;
  map<size_t,long long> hist;
  do{ if(a[0]<A){ swap(a[0],*find(a.begin(),a.end(),A)); sort(a.begin()+1,a.end()); } if(a[0]>A)break; tot++; if(part2>=0 && a[1]%4!=part2)continue; int s[12];s[0]=0;for(int i=0;i<11;i++)s[i+1]=a[i];
    // canonical: sequence s (cycle), min over x->ux+b, generator power e, start: normalise start=0
    bool can=true;long long stab=0;
    for(int u:un){ for(int e:un){ for(int st=0;st<n&&can;st++){ // start at s[st], translate to 0
        int cmp=0;for(int j=0;j<n;j++){int v=(u*(s[(st+e*j)%n]-s[st]+n))%n; if(v!=s[j]){cmp=v<s[j]?-1:1;break;}}
        if(cmp<0)can=false; if(cmp==0)stab++; } if(!can)break;} if(!can)break;}
    if(!can)continue; reps++; weighted+=192/stab;
    P d,di,ci;for(int j=0;j<n;j++)d[s[j]]=s[(j+1)%n];for(int j=0;j<n;j++){di[d[j]]=j;ci[c[j]]=j;}
    P d4;for(int i=0;i<n;i++)d4[i]=d[d[d[d[i]]]];
    U start=part(d4); if(start==target){ok++;triv++;continue;}
    unordered_set<U> seen{start};vector<U>q{start};bool f=false;
    for(size_t i=0;i<q.size()&&!f;i++)for(const P*g:{&ci,&di}){U x=img(q[i],*g);if(x==target){f=true;break;}if(seen.insert(x).second)q.push_back(x);}
    mx=max(mx,q.size()); if(f)ok++;else{fail++;printf("FAIL ");for(int j=0;j<n;j++)printf("%d ",s[j]);puts("");}
  }while(next_permutation(a.begin(),a.end()));
  printf("12-cycles %lld reps %lld weighted(cycles) %lld ok %lld trivially %lld fail %lld maxorbit %zu\n",tot,reps,weighted,ok,triv,fail,mx);
}
