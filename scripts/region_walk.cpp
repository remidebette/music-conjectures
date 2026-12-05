// Walk the connected fundamental domains of a note grid from one of them, by steps (one vertex
// replaced by another of its orbit, the domain then moved back by the group so that its orbit-0
// vertex is the origin), and count the domains reached. When that count equals the count of
// scripts/region_count.cpp, every domain is reached from any other, up to the group: the claim
// of notes/drafts/periodic-swaps.lean for that grid. Patterns and arguments as in
// scripts/region_count.cpp.
//
// Build and run:
//     g++ -O2 -o out/region_walk scripts/region_walk.cpp
//     out/region_walk 12 4 3 2           # 1402584 reached, about 35 s
// Enumeration, not a proof.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_set>
#include <deque>
#include <cstdint>
using namespace std;
int M, SA, SB, PAT, K; const int OFF = 40, W = 80;
inline int enc(int a, int b, int t) { return ((a + OFF) * W + (b + OFF)) * 2 + t; }
inline void dec(int v, int &a, int &b, int &t) { t = v & 1; v >>= 1; b = v % W - OFF; a = v / W - OFF; }
inline int orbit(int v) { int a, b, t; dec(v, a, b, t); return ((((SA * a + SB * b) % M) + M) % M) * 2 + t; }
int nb(int v, int *out) {
  int a, b, t; dec(v, a, b, t); int n = 0;
  if (PAT == 2) { if (t == 0) { out[n++] = enc(a, b, 1); out[n++] = enc(a, b - 1, 1); out[n++] = enc(a + 1, b, 1); }
                  else { out[n++] = enc(a, b, 0); out[n++] = enc(a, b + 1, 0); out[n++] = enc(a - 1, b, 0); } }
  else { out[n++] = enc(a + 1, b, 0); out[n++] = enc(a - 1, b, 0); out[n++] = enc(a, b + 1, 0); out[n++] = enc(a, b - 1, 0);
         if (PAT == 1) { out[n++] = enc(a + 1, b + 1, 0); out[n++] = enc(a - 1, b - 1, 0); } }
  return n;
}
typedef vector<int> Dom;
string canon(Dom d) {                       // the copy whose orbit-0 vertex is the origin
  int o = enc(0, 0, 0), shift = 0;
  for (int v : d) if (orbit(v) == 0) shift = o - v;
  for (int &v : d) v += shift;
  sort(d.begin(), d.end());
  string s; for (int v : d) { s.push_back((char)(v & 255)); s.push_back((char)(v >> 8)); }
  return s;
}
Dom fromKey(const string &s) { Dom d; for (size_t i = 0; i < s.size(); i += 2) d.push_back((unsigned char)s[i] | ((unsigned char)s[i + 1] << 8)); return d; }
bool connected(const Dom &d) {
  static int mark[W * W * 2]; static int stamp = 0; stamp++;
  for (int v : d) mark[v] = stamp;
  vector<int> st{d[0]}; mark[d[0]] = -stamp; int seen = 1, out[6];
  while (!st.empty()) { int v = st.back(); st.pop_back(); int n = nb(v, out);
    for (int j = 0; j < n; j++) if (mark[out[j]] == stamp) { mark[out[j]] = -stamp; seen++; st.push_back(out[j]); } }
  return seen == (int)d.size();
}
int main(int c, char **v) {
  M = atoi(v[1]); SA = atoi(v[2]); SB = atoi(v[3]); PAT = atoi(v[4]); K = M * (PAT == 2 ? 2 : 1);
  // a first domain, grown greedily from the origin
  Dom d{enc(0, 0, 0)}; vector<char> used(64, 0); used[0] = 1;
  while ((int)d.size() < K) { bool grew = false; int out[6];
    for (size_t i = 0; i < d.size() && !grew; i++) { int n = nb(d[i], out);
      for (int j = 0; j < n && !grew; j++) if (!used[orbit(out[j])] && find(d.begin(), d.end(), out[j]) == d.end()) { used[orbit(out[j])] = 1; d.push_back(out[j]); grew = true; } }
    if (!grew) { printf("greedy start failed\n"); return 1; } }
  unordered_set<string> seen; deque<string> queue; string k0 = canon(d); seen.insert(k0); queue.push_back(k0);
  unsigned long long swaps = 0; long maxdeg = 0, mindeg = 1 << 30;
  while (!queue.empty()) {
    Dom cur = fromKey(queue.front()); queue.pop_front(); long deg = 0;
    static int inD[W * W * 2]; for (int x : cur) inD[x] = 1;
    for (size_t i = 0; i < cur.size(); i++) {
      int x = cur[i], ox = orbit(x); Dom rest; for (int y : cur) if (y != x) rest.push_back(y);
      vector<int> cands; int out[6];
      for (int r : rest) { int n = nb(r, out); for (int j = 0; j < n; j++) { int y = out[j];
        if (!inD[y] && orbit(y) == ox && find(cands.begin(), cands.end(), y) == cands.end()) cands.push_back(y); } }
      for (int y : cands) { Dom e = rest; e.push_back(y); if (!connected(e)) continue; deg++; swaps++;
        string k = canon(e); if (seen.insert(k).second) queue.push_back(k); }
    }
    for (int x : cur) inD[x] = 0;
    if (deg > maxdeg) maxdeg = deg; if (deg < mindeg) mindeg = deg;
  }
  printf("%d notes (%d,%d) pattern %d: %zu domains reached from one; swaps per domain from %ld to %ld (%llu in all)\n", M, SA, SB, PAT, seen.size(), mindeg, maxdeg, swaps);
}
