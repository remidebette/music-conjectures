// Cliques of order-defined Cayley graphs on Z/N (N <= 320), for the zero sets of spectral rhythms.
//
// Exploration, not proof. For a set Z of divisors of N, the graph on Z/N joins x and y when the
// order of x - y is in Z; a rhythm with zero set containing Z and K onsets is spectral when the
// graph has a K-clique (its spectrum). The program reads zero sets, one per line as lists of
// divisors ("d1,d2,..." or "-" for the empty set), in an order where every subset comes before
// its supersets (as `fuglede_270_delsarte.py` prints them), and decides for each, by a complete
// branch and bound search with a greedy colouring bound, whether the graph has a K-clique. A
// clique can be taken to contain 0 (translation) and N/d, for d the largest order among its other
// elements (a unit maps an element of order d to N/d); the other elements then have order at most
// d. A superset of a zero set with a clique has one too. A search that passes `limit` nodes is
// left undecided. It prints the minimal zero sets with a clique and the undecided ones.
//
//   g++ -O2 -std=c++17 -o /tmp/fcl scripts/fuglede_cyclic_cliques.cpp
//   python scripts/fuglede_270_delsarte.py --k 15 | /tmp/fcl 270 15 300000000
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <vector>
#include <string>
static int N, K; static const int W = 5, MAXN = 64 * W;
struct Set {
  uint64_t w[W] = {};
  void set(int i) { w[i >> 6] |= uint64_t(1) << (i & 63); }
  void reset(int i) { w[i >> 6] &= ~(uint64_t(1) << (i & 63)); }
  bool any() const { uint64_t s = 0; for (int k = 0; k < W; k++) s |= w[k]; return s; }
  int count() const { int c = 0; for (int k = 0; k < W; k++) c += __builtin_popcountll(w[k]); return c; }
  int first() const { for (int k = 0; k < W; k++) if (w[k]) return 64 * k + __builtin_ctzll(w[k]); return -1; }
  Set operator&(const Set& o) const { Set r; for (int k = 0; k < W; k++) r.w[k] = w[k] & o.w[k]; return r; }
  Set& operator&=(const Set& o) { for (int k = 0; k < W; k++) w[k] &= o.w[k]; return *this; }
  Set operator~() const { Set r; for (int k = 0; k < W; k++) r.w[k] = ~w[k]; return r; }
};
static Set adj[MAXN];
static long nodes, limit; static bool aborted;
static bool clique(Set cand, int need) {
  if (++nodes > limit) { aborted = true; return false; }
  if (need == 0) return true;
  if (cand.count() < need) return false;
  { Set rest = cand; int col = 0;
    while (rest.any()) { Set q = rest; col++;
      while (q.any()) { int v = q.first(); rest.reset(v); q.reset(v); q &= ~adj[v]; }
      if (col >= need) break; }
    if (col < need) return false; }
  while (cand.any()) {
    if (cand.count() < need) return false;
    int v = cand.first(); cand.reset(v);
    if (clique(cand & adj[v], need - 1)) return true;
    if (aborted) return false;
  }
  return false;
}
int main(int argc, char** argv) {
  if (argc < 4) { fprintf(stderr, "usage: fcl N K limit < zero-sets\n"); return 1; }
  N = atoi(argv[1]); K = atoi(argv[2]); limit = atol(argv[3]);
  if (N > MAXN || K < 2) { fprintf(stderr, "need N <= %d and K >= 2\n", MAXN); return 1; }
  std::vector<std::vector<int>> found, unknown; long total = 0, searched = 0;
  char buf[4096];
  auto sub = [](const std::vector<int>& a, const std::vector<int>& b) {  // a subset of b
    for (int x : a) { bool f = false; for (int y : b) if (x == y) f = true; if (!f) return false; } return true; };
  while (fgets(buf, sizeof buf, stdin)) {
    std::vector<int> Z; char* p = buf;
    if (*p != '-') while (*p && *p != '\n') { Z.push_back(strtol(p, &p, 10)); if (*p == ',') p++; }
    total++;
    bool sup = false; for (auto& f : found) if (sub(f, Z)) { sup = true; break; }
    if (sup) { found.push_back(Z); continue; }
    searched++;
    std::vector<char> inZ(N + 1, 0); for (int d : Z) inZ[d] = 1;
    for (int x = 0; x < N; x++) { adj[x] = Set(); for (int y = 0; y < N; y++) if (x != y && inZ[N / std::gcd(((x - y) % N + N) % N, N)]) adj[x].set(y); }
    bool c = false; nodes = 0; aborted = false;
    for (int j = (int)Z.size() - 1; j >= 0 && !c && !aborted; j--) {
      int d = Z[j], v = N / d;
      Set cand = adj[0] & adj[v];
      for (int x = 0; x < N; x++) { int o = N / std::gcd(x, N); int oj = -1; for (int t = 0; t < (int)Z.size(); t++) if (Z[t] == o) oj = t; if (oj > j) cand.reset(x); }
      cand.reset(v);
      c = clique(cand, K - 2);
    }
    if (c) found.push_back(Z); else if (aborted) unknown.push_back(Z);
    if (searched % 50 == 0) { fprintf(stderr, "%ld read, %ld searched, %zu clique, %zu undecided\n", total, searched, found.size(), unknown.size()); }
  }
  printf("N = %d, K = %d: %ld zero sets read, %ld searched, %zu with a clique, %zu undecided\n", N, K, total, searched, found.size(), unknown.size());
  std::vector<std::vector<int>> mins;
  for (auto& f : found) { bool m = true; for (auto& g : found) if (&g != &f && g.size() < f.size() && sub(g, f)) { m = false; break; } if (m) mins.push_back(f); }
  printf("minimal ones: %zu\n", mins.size());
  auto pr = [](const char* t, const std::vector<int>& Z) { printf("%s ", t); for (size_t i = 0; i < Z.size(); i++) printf(i ? ",%d" : "%d", Z[i]); printf("\n"); };
  for (auto& f : mins) pr("clique", f);
  for (auto& u : unknown) pr("undecided", u);
}
