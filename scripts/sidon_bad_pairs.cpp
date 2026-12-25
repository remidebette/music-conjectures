// Bad pairs of the quadratic sections (x, g(z), y, h(z)), z = (x, y), of W2(F_q) x F_q x F_q, q = 2^a: the
// pairs {v, w} of nonzero distinct elements of F_q^2 with x1 x2 + B_g(v, w) = 0 and B_h(v, w) = 0 (see
// scripts/sidon_sections_kernel.cpp). The section is a Sidon set exactly when there is none. Looks for
// sections with few of them. Used for the note notes/problems/green31-mixing-testbed.md. Search, not proof.
//
// Build:  g++ -O3 -march=native -fopenmp -o out/sidon_bad_pairs scripts/sidon_bad_pairs.cpp
// Use:    out/sidon_bad_pairs family a 0|1
//           all h with one or two monomials, first coefficient 1; g with one monomial (0), or one or two (1),
//           with coefficients. Prints the least number k of bad pairs. family 4 1: 15; family 5 0: 155.
//         out/sidon_bad_pairs anneal a seconds 0|1 seeds      (a <= 4)
//           annealing over all quadratic g and h (0), or over all h with g = y^3 (1).
// Coefficients print as integers whose bits are the coordinates in F_2[X] modulo POLY[a].
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;typedef uint8_t u8;int a,q,POLY[]={0,3,7,11,19,37,67};u8 T[64][64],F[64][6];
int mul(int u,int v){int r=0;while(v){if(v&1)r^=u;u<<=1;if(u&q)u^=POLY[a];v>>=1;}return r;}
struct Mo{int t,i,j;};string nm(Mo m){char s[40];if(m.t==2)sprintf(s,"x^%d y^%d",1<<m.i,1<<m.j);else sprintf(s,"%c^%d",m.t?'y':'x',(1<<m.i)+(1<<m.j));return s;}
int pv(Mo m,int x,int y,int X,int Y){if(m.t==2)return T[F[x][m.i]][F[Y][m.j]]^T[F[X][m.i]][F[y][m.j]];int u=m.t?y:x,v=m.t?Y:X;return T[F[u][m.i]][F[v][m.j]]^T[F[u][m.j]][F[v][m.i]];}
int anneal_main(int c,char**v){a=atoi(v[1]);double sec=atof(v[2]);int fix=atoi(v[3]),seeds=atoi(v[4]);q=1<<a;int d=2*a,N=1<<d;vector<int>p1,p2;for(int i=1;i<N;i++)for(int j=i+1;j<N;j++){p1.push_back(i);p2.push_back(j);}int P=(p1.size()+63)/64*64,P0=p1.size();
 vector<vector<u8>> M;for(int i=0;i<d;i++)for(int j=0;j<i;j++){vector<u8> m(P,0);for(int p=0;p<P0;p++)m[p]=((p1[p]>>i&p2[p]>>j&1)^(p1[p]>>j&p2[p]>>i&1))?255:0;M.push_back(m);}
 vector<u8> base(P,255);for(int p=0;p<P0;p++){int y=p1[p]>>a,Y=p2[p]>>a;base[p]=mul(p1[p]&(q-1),p2[p]&(q-1))^(fix?mul(mul(y,Y),y^Y):0);} // a<=4
 int B=2*a;int gb=1e9;vector<u8> bestC;
 #pragma omp parallel for schedule(dynamic,1)
 for(int s=0;s<seeds;s++){mt19937_64 R(s+1);vector<u8> C=base,sel(M.size()*B,0);auto flip=[&](int m,int bt){u8 b=1<<bt;u8*x=C.data(),*y=M[m].data();int z=0;
#pragma omp simd reduction(+:z)
   for(int p=0;p<P;p++){x[p]^=y[p]&b;z+=x[p]==0;}return z;};
  auto padfix=[&](){for(int p=P0;p<P;p++)C[p]=255;};
  int k=0;for(size_t m=0;m<M.size();m++)for(int b=fix?a:0;b<B;b++)if(R()&1)k=flip(m,b);padfix();int lb=k;vector<u8> bc=C;double st=omp_get_wtime();double T=1;
  for(long it=0;;it++){if(it%256==0){double e=(omp_get_wtime()-st)/sec;if(e>1)break;T=3.0*pow(0.1,fmod(e*4,1));}
   int m=R()%M.size(),b=fix?a+R()%a:R()%B;int z=flip(m,b);if(z<=k||exp((k-z)/T)*18446744073709551615.0>(double)R()){k=z;if(k<lb){lb=k;bc=C;if(!k)break;}}else flip(m,b);}
  #pragma omp critical
  {if(lb<gb){gb=lb;bestC=bc;}}}
 printf("q=%d %s: least k (bad pairs) %d of %d; random mean %.0f\n",q,fix?"g=y^3":"all g",gb,P0,(double)P0/(q*q));
 return 0;}
int main(int c,char**v){
 if(c==6&&!strcmp(v[1],"anneal"))return anneal_main(c-1,v+1);
 if(c!=4||strcmp(v[1],"family")){fprintf(stderr,"use: family a 0|1 | anneal a seconds 0|1 seeds\n");return 2;}
 c--;v++;a=atoi(v[1]);int twog=atoi(v[2]);q=1<<a;for(int u=0;u<q;u++){for(int w=0;w<q;w++)T[u][w]=mul(u,w);F[u][0]=u;for(int i=1;i<a;i++)F[u][i]=mul(F[u][i-1],F[u][i-1]);}
 vector<Mo> M;for(int t=0;t<2;t++)for(int i=0;i<a;i++)for(int j=i+1;j<a;j++)M.push_back({t,i,j});for(int i=0;i<a;i++)for(int j=0;j<a;j++)M.push_back({2,i,j});int N=q*q,nm_=M.size();
 struct G{int m1,c1,m2,c2;};vector<G> gs;for(int m=0;m<nm_;m++)for(int c1=1;c1<q;c1++){if(M[m].t&&c1>1&&__gcd((M[m].t==1?(1<<M[m].i)+(1<<M[m].j):1<<M[m].j),q-1)==1)continue;gs.push_back({m,c1,0,0});if(twog)for(int m2=m+1;m2<nm_;m2++)for(int c2=1;c2<q;c2++)gs.push_back({m,c1,m2,c2});}
 int best=1e9;map<int,string> ex;
 #pragma omp parallel for schedule(dynamic,1)
 for(size_t gi=0;gi<gs.size();gi++){G g=gs[gi];vector<array<u8,4>> L;for(int z=1;z<N;z++)for(int w=z+1;w<N;w++){int x=z%q,y=z/q,X=w%q,Y=w/q;int r=T[x][X]^T[g.c1][pv(M[g.m1],x,y,X,Y)];if(g.c2)r^=T[g.c2][pv(M[g.m2],x,y,X,Y)];if(!r)L.push_back({(u8)x,(u8)y,(u8)X,(u8)Y});}
  int P=L.size();vector<vector<u8>> V(nm_,vector<u8>(P));for(int m=0;m<nm_;m++)for(int p=0;p<P;p++)V[m][p]=pv(M[m],L[p][0],L[p][1],L[p][2],L[p][3]);
  vector<u8> w(P);auto test=[&](const string&s){int k=0;for(int p=0;p<P;p++)k+=w[p]==0;if(k<=best)
  #pragma omp critical
   if(k<best||(k==best&&!ex.count(k))){best=k;ex[k]=s;}};
  string gn=to_string(g.c1)+" "+nm(M[g.m1])+(g.c2?" + "+to_string(g.c2)+" "+nm(M[g.m2]):"");
  for(int m=0;m<nm_;m++){w=V[m];test("g="+gn+", h="+nm(M[m]));for(int m2=m+1;m2<nm_;m2++)for(int e=1;e<q;e++){int k=0;const u8*A=V[m].data(),*B=V[m2].data();
     // compare B*e with A via table
     const u8*Te=T[e];for(int p=0;p<P&&k<=best;){int en=min(P,p+4096);for(;p<en;p++)k+=Te[B[p]]==A[p];}
     if(k<=best){
     #pragma omp critical
      if(k<best){best=k;ex[k]="g="+gn+", h="+nm(M[m])+" + "+to_string(e)+" "+nm(M[m2]);}}}}}
 printf("q=%d, %zu g: least k = %d, k/q^2 = %.3f; %s\n",q,gs.size(),best,(double)best/(q*q),ex[best].c_str());
}
