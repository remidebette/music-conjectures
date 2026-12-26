// Largest Sidon subset (in the sense of Babai and Sos) of a quadratic section (x, g(z), y, h(z)), z = (x, y),
// of W2(F_q) x F_q x F_q, q = 2^a, found by local search. Used for the note
// notes/problems/green31-mixing-testbed.md. Search, not proof.
//
// Build:  g++ -O3 -march=native -fopenmp -o out/sidon_section_deletion scripts/sidon_section_deletion.cpp
// Use:    out/sidon_section_deletion section a seconds (g|h c t i j)...
//           each group of five adds to g or h the term c x^(2^i + 2^j) (t = 0), c y^(2^i + 2^j) (t = 1) or
//           c x^(2^i) y^(2^j) (t = 2); c is an integer whose bits are the coordinates in F_2[X] modulo
//           POLY[a]. Prints the number k of bad pairs, then the best subset, checked directly in the group.
//           section 4 40 g 1 2 0 0 h 1 1 0 2 h 8 2 0 2: k = 15, 144 of 256 points.
//         out/sidon_section_deletion line s seconds
//           for h = 2^s, the largest set W of F_{h^2} found with no y, y + v, y + w, y + v + w, where v and w
//           are nonzero, distinct, and w / v is in F_h. line 2 40: 9; line 3 40: 23; line 4 40: 54.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;int a,q,POLY[]={0,3,7,11,19,37,67};
int mul(int u,int v){int r=0;while(v){if(v&1)r^=u;u<<=1;if(u&q)u^=POLY[a];v>>=1;}return r;}int fr(int u,int i){while(i--)u=mul(u,u);return u;}
struct Te{int c,t,i,j;};
int line_main(int c,char**v){int s=atoi(v[1]);double sec=atof(v[2]);int h=1<<s,q=h*h;int PO[]={0,3,7,11,19};auto mul=[&](int x,int y){int r=0;while(y){if(y&1)r^=x;x<<=1;if(x&h)x^=PO[s];y>>=1;}return r;};
 // F_{h^2} = F_h^2 as a vector space
 vector<array<int,3>> L;set<array<int,3>> st;for(int z=1;z<q;z++)for(int t=2;t<h;t++){int w=mul(z%h,t)|mul(z/h,t)<<s;array<int,3>a{z,w,z^w};sort(a.begin(),a.end());st.insert(a);}L.assign(st.begin(),st.end());int bst=0;
 #pragma omp parallel for
 for(int sd=0;sd<8;sd++){mt19937_64 R(sd+5);vector<char> T(q,0);int sz=0,lb=0;double t0=omp_get_wtime();for(long it=0;it%1024||omp_get_wtime()-t0<sec;it++){int x=R()%q;if(T[x]){if(R()%(100*(sd+1))==0){T[x]=0;sz--;}continue;}int f=0,w=0;for(size_t e=0;e<L.size()&&f<2;e++){auto&t=L[e];if(T[x^t[0]]&&T[x^t[1]]&&T[x^t[2]]){f++;w=e;}}if(!f){T[x]=1;sz++;}else if(f==1){T[x^L[w][R()%3]]=0;T[x]=1;}lb=max(lb,sz);}
 #pragma omp critical
 bst=max(bst,lb);}
 printf("h=%d: W of %d points in %d = %.3f; |W|/h^1.5 = %.3f; Sidon subset of the section %d = %.3f sqrt n\n",h,bst,q,(double)bst/q,bst/pow(h,1.5),bst*q,(double)bst/q); return 0;}
int main(int c,char**v){
 if(c==4&&!strcmp(v[1],"line"))return line_main(c-1,v+1);
 if(c<9||strcmp(v[1],"section")||(c-4)%5){fprintf(stderr,"use: section a seconds (g|h c t i j)... | line s seconds\n");return 2;}
 c--;v++;a=atoi(v[1]);double sec=atof(v[2]);q=1<<a;int N=q*q;vector<Te> f[2];for(int k=3;k+4<c;k+=5)f[v[k][0]=='h'].push_back({atoi(v[k+1]),atoi(v[k+2]),atoi(v[k+3]),atoi(v[k+4])});
 auto ev=[&](int w,int z){int x=z%q,y=z/q,r=0;for(auto&m:f[w]){int u=m.t==1?y:x,s=m.t==0?x:y;r^=mul(m.c,mul(fr(u,m.i),fr(s,m.j)));}return r;};
 vector<int> gv(N),hv(N);for(int z=0;z<N;z++){gv[z]=ev(0,z);hv[z]=ev(1,z);}
 vector<vector<int>> mt(q,vector<int>(q));for(int i=0;i<q;i++)for(int j=0;j<q;j++)mt[i][j]=mul(i,j);
 auto C=[&](int z,int w){return ((gv[z^w]^gv[z]^gv[w]^mt[z%q][w%q])==0)&&((hv[z^w]^hv[z]^hv[w])==0);};
 set<array<int,3>> pl;int k=0;for(int z=1;z<N;z++)for(int w=z+1;w<N;w++)if(C(z,w)){k++;array<int,3>t{z,w,z^w};sort(t.begin(),t.end());pl.insert(t);}
 vector<array<int,3>> L(pl.begin(),pl.end());map<int,int> deg;for(auto&t:L)for(int e:t)deg[e]++;map<int,int> dd;for(auto&p:deg)dd[p.second]++;
 printf("q=%d k=%d planes=%zu, points on planes %zu, degrees:",q,k,L.size(),deg.size());for(auto&p:dd)printf(" %dx%d",p.second,p.first);puts("");
 // best subspace-type bound: half-space count
 int hb=0;for(int l=1;l<N;l++){int in=0;for(auto&t:L)in+=!(__builtin_popcount(l&t[0])&1)&&!(__builtin_popcount(l&t[1])&1);if(!in)hb++;}printf("hyperplanes containing no bad plane: %d (each gives %d points)\n",hb,N/2);
 int bst=0;vector<char> BT;
 #pragma omp parallel for
 for(int s=0;s<8;s++){mt19937_64 R(s+5);vector<char> T(N,0);int sz=0,lb=0;double st=omp_get_wtime();vector<char> bT;int noise=200*(1+s);
  for(long it=0;it%1024||omp_get_wtime()-st<sec;it++){int x=R()%N;if(T[x]){if(R()%noise==0){T[x]=0;sz--;}continue;}int fl=0,w=0;for(size_t e=0;e<L.size()&&fl<2;e++){auto&t=L[e];if(T[x^t[0]]&&T[x^t[1]]&&T[x^t[2]]){fl++;w=e;}}
   if(!fl){T[x]=1;sz++;if(sz>lb){lb=sz;bT=T;}}else if(fl==1){T[x^L[w][R()%3]]=0;T[x]=1;}}
  #pragma omp critical
  if(lb>bst){bst=lb;BT=bT;}}
 // direct check in W2(F_q) x F_q^2, Babai-Sos
 unordered_map<uint32_t,int> cn;vector<int> P;for(int z=0;z<N;z++)if(BT[z])P.push_back(z);bool ok=true;auto sum=[&](int z,int w){return (uint32_t)(((z^w)<<(2*a))|((gv[z]^gv[w]^mt[z%q][w%q])<<a)|(hv[z]^hv[w]));};
 for(size_t i=0;i<P.size();i++)for(size_t j=0;j<i;j++)if(cn[sum(P[i],P[j])]++)ok=false;for(int z:P)if(cn.count(sum(z,z))&&cn[sum(z,z)])ok=false;
 printf("largest Sidon subset found %d of %d = %.3f, direct check %s\n",bst,N,(double)bst/N,ok?"ok":"BAD");}
