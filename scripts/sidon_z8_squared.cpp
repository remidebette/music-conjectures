#include <bits/stdc++.h>
using namespace std;
// The largest Sidon sets (Babai-Sos) of (Z/8)^2 that contain 0, by backtracking: their size, their number,
// and how many elements fall in each class modulo 2.  g++ -O2 -o sidon_z8_squared sidon_z8_squared.cpp; ./sidon_z8_squared
// Prints: best 8 count 1536, every one with classes of 4, 2, 2 and 0 elements.
int best=0; vector<int> cur; long long cnt=0; map<string,long long> shapes;
int cntSum[64], dblSum[64];
inline int add(int a,int b){return (((a&7)+(b&7))&7)|((((a>>3)+(b>>3))&7)<<3);}
bool can(int x){
  int d=add(x,x); if(cntSum[d]) return false;       // 2x = s+t
  static int seen[64]; static int stamp=0; ++stamp;
  for(int s:cur){int v=add(x,s); if(cntSum[v]||dblSum[v]||seen[v]==stamp) return false; seen[v]=stamp;}
  return true;}
void rec(int start){
  if((int)cur.size()>best){best=cur.size();cnt=0;shapes.clear();}
  if((int)cur.size()==best){cnt++; 
    int m2[4]={0,0,0,0}; for(int s:cur) m2[(s&1)|(((s>>3)&1)<<1)]++;
    sort(m2,m2+4); char buf[64]; sprintf(buf,"%d%d%d%d",m2[0],m2[1],m2[2],m2[3]); shapes[buf]++;
    if(cnt<=3&&best>=8){for(int s:cur)printf("(%d,%d) ",s&7,s>>3);puts("");}}
  if((int)cur.size()+ (64-start) <= best-1) return;
  for(int x=start;x<64;x++) if(can(x)){
    for(int s:cur) cntSum[add(x,s)]++; dblSum[add(x,x)]++; cur.push_back(x);
    rec(x+1);
    cur.pop_back(); dblSum[add(x,x)]--; for(int s:cur) cntSum[add(x,s)]--; }
}
int main(){cur.push_back(0);dblSum[0]=1;rec(1);printf("best %d count %lld\n",best,cnt);for(auto&p:shapes)printf("mod2 fibre sizes %s : %lld\n",p.first.c_str(),p.second);}
