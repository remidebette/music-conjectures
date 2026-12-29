// Sidon sets of Z^m made of words over a Sidon alphabet (default use: 0 1 3, whose sums stay below 8, so the
// set is also a Sidon set of (Z/8)^m): random greedy, then remove one to three words and refill, keeping the
// result when it is not smaller. Prints the largest size reached. A lower bound only.
// g++ -O2 -o sidon_alphabet_words sidon_alphabet_words.cpp; ./sidon_alphabet_words SECONDS SEED m digit...
// With 12 s, seed 1 and digits 0 1 3: m = 2, ..., 7 -> 6, 12, 22, 41, 74, 136 (2^m = 4, ..., 128).
// The numbers depend on the machine's speed.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  double secs=atof(argv[1]); mt19937 rng(atoi(argv[2])); int m=atoi(argv[3]);
  vector<long long> dig; for(int i=4;i<argc;i++) dig.push_back(atoll(argv[i]));
  long long base=2*dig.back()+1; int A=dig.size();
  vector<long long> W; long long cnt=1; for(int i=0;i<m;i++) cnt*=A;
  for(long long c=0;c<cnt;c++){ long long x=c,v=0,p=1; for(int i=0;i<m;i++){ v+=dig[x%A]*p; p*=base; x/=A;} W.push_back(v);}
  int N=W.size(); unordered_map<long long,int> sums; sums.reserve(1<<22);
  vector<int> S; vector<char> in(N,0);
  auto can=[&](int x){ if(in[x]) return false; auto it=sums.find(2*W[x]); if(it!=sums.end()&&it->second) return false;
    for(int s:S){ auto jt=sums.find(W[x]+W[s]); if(jt!=sums.end()&&jt->second) return false;} return true;};
  auto ins=[&](int x){ for(int s:S) sums[W[x]+W[s]]++; sums[2*W[x]]++; S.push_back(x); in[x]=1;};
  auto del=[&](int idx){ int x=S[idx]; S[idx]=S.back(); S.pop_back(); in[x]=0; sums[2*W[x]]--; for(int s:S) sums[W[x]+W[s]]--;};
  vector<int> order(N); iota(order.begin(),order.end(),0);
  auto fill=[&](){ shuffle(order.begin(),order.end(),rng); for(int x:order) if(can(x)) ins(x);};
  fill(); int best=S.size(); auto t0=chrono::steady_clock::now();
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    vector<int> saved=S; int r=1+rng()%3; for(int i=0;i<r&&!S.empty();i++) del(rng()%S.size());
    fill(); if(S.size()<saved.size()){ while(!S.empty()) del(S.size()-1); for(int x:saved) ins(x);} best=max(best,(int)S.size()); }
  printf("%d",best);
}
