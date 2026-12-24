// Spectral rhythms of 15 onsets on 180 pulses: which zero sets a counterexample would need.
//
// Exploration, not proof. A rhythm A of 15 onsets in Z/180 has the zero set
// Z_A = { d | 180, d > 1 : Phi_d divides the mask of A }. It tiles exactly when some i in {1, 2}
// has 3^i, 5 and 3^i * 5 in Z_A (Coven-Meyerowitz, T1 and T2, for a size with two primes;
// in Lean, `tiles_iff_satisfiesT1_and_satisfiesT2`). It is spectral exactly when the Cayley graph
// on Z/180 joining x and y when the order of x - y is in Z_A has a clique of 15 vertices (the
// spectrum). Known from the Lean files: 2 and 4 are not in Z_A (2 does not divide 15), and at most
// one of 3, 9 is (9 does not divide 15).
//
// The program runs over every such pattern that fails the tiling test and decides, by a complete
// branch and bound search, whether the graph has a clique of 15 vertices. It prints the patterns
// that do (the zero sets a counterexample would need) and the minimal ones among them.
//
//   g++ -O2 -std=c++17 -o /tmp/f180 scripts/fuglede_180_fifteen.cpp && /tmp/f180
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>

static const int N = 180, K = 15;
// A set of residues as three 64-bit words (portable; no compiler extension).
struct Set {
  uint64_t w[3] = {0, 0, 0};
  void set(int i) { w[i >> 6] |= uint64_t(1) << (i & 63); }
  void reset(int i) { w[i >> 6] &= ~(uint64_t(1) << (i & 63)); }
  void reset() { w[0] = w[1] = w[2] = 0; }
  bool any() const { return w[0] | w[1] | w[2]; }
  int count() const {
    return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
  }
  int first() const {
    for (int k = 0; k < 3; k++)
      if (w[k]) return 64 * k + __builtin_ctzll(w[k]);
    return -1;
  }
  Set operator&(const Set& o) const {
    Set r;
    for (int k = 0; k < 3; k++) r.w[k] = w[k] & o.w[k];
    return r;
  }
  Set& operator&=(const Set& o) {
    for (int k = 0; k < 3; k++) w[k] &= o.w[k];
    return *this;
  }
  Set operator~() const {
    Set r;
    for (int k = 0; k < 3; k++) r.w[k] = ~w[k];
    return r;
  }
};

static std::vector<int> divs;  // divisors > 1, excluding 2 and 4
static Set adj[N];

static int ord(int x) { return N / std::gcd(x, N); }

// Is there a clique of `need` more vertices inside `cand`?
static bool clique(Set cand, int need) {
  if (need == 0) return true;
  if (cand.count() < need) return false;
  // greedy colouring bound
  {
    Set rest = cand;
    int colours = 0;
    while (rest.any()) {
      Set q = rest;
      colours++;
      while (q.any()) {
        int v = q.first();
        rest.reset(v);
        q.reset(v);
        q &= ~adj[v];
      }
      if (colours >= need) break;
    }
    if (colours < need) return false;
  }
  while (cand.any()) {
    if (cand.count() < need) return false;
    int v = cand.first();
    cand.reset(v);
    if (clique(cand & adj[v], need - 1)) return true;
  }
  return false;
}

int main() {
  for (int d = 3; d <= N; d++)
    if (N % d == 0 && d != 4) divs.push_back(d);
  int m = divs.size();
  int i3 = -1, i9 = -1, i5 = -1, i15 = -1, i45 = -1;
  for (int j = 0; j < m; j++) {
    if (divs[j] == 3) i3 = j;
    if (divs[j] == 9) i9 = j;
    if (divs[j] == 5) i5 = j;
    if (divs[j] == 15) i15 = j;
    if (divs[j] == 45) i45 = j;
  }
  std::vector<int> found;
  long checked = 0;
  for (int mask = 0; mask < (1 << m); mask++) {
    bool h3 = mask >> i3 & 1, h9 = mask >> i9 & 1, h5 = mask >> i5 & 1;
    if (h3 && h9) continue;
    bool tiles = h5 && ((h3 && (mask >> i15 & 1)) || (h9 && (mask >> i45 & 1)));
    if (tiles) continue;
    // monotone: a superset of a pattern with a clique has one too
    bool super = false;
    for (int f : found)
      if ((f & mask) == f) { super = true; break; }
    if (super) { found.push_back(mask); continue; }
    checked++;
    for (int x = 0; x < N; x++) {
      adj[x].reset();
      for (int y = 0; y < N; y++)
        if (x != y) {
          int o = ord(((x - y) % N + N) % N);
          for (int j = 0; j < m; j++)
            if ((mask >> j & 1) && divs[j] == o) { adj[x].set(y); break; }
        }
    }
    if (clique(adj[0], K - 1)) found.push_back(mask);
  }
  printf("patterns searched: %ld, with a 15-clique: %zu\n", checked, found.size());
  std::vector<int> minimal;
  for (int f : found) {
    bool isMin = true;
    for (int g : found)
      if (g != f && (g & f) == g) { isMin = false; break; }
    if (isMin) minimal.push_back(f);
  }
  printf("minimal ones: %zu\n", minimal.size());
  for (int f : minimal) {
    printf("{");
    bool first = true;
    for (int j = 0; j < m; j++)
      if (f >> j & 1) { printf(first ? "%d" : ", %d", divs[j]); first = false; }
    printf("}\n");
  }
}
