// Spectral rhythms of 3q onsets on 36q pulses (q = 5: 15 on 180; q = 7: 21 on 252), step 1:
// which zero sets a counterexample to Fuglede's conjecture would need.
//
// Exploration, not proof. A rhythm A of K = 3q onsets in Z/N, N = 36q, has the zero set
// Z_A = { d | N, d > 1 : Phi_d divides the mask of A }. It tiles exactly when some i in {1, 2}
// has 3^i, q and 3^i q in Z_A (Coven-Meyerowitz, T1 and T2, for a size with two primes;
// in Lean, `tiles_iff_satisfiesT1_and_satisfiesT2`). It is spectral exactly when the Cayley graph
// on Z/N joining x and y when the order of x - y is in Z_A has a clique of K vertices (the
// spectrum). 2 and 4 are not in Z_A (2 does not divide K), and at most one of 3, 9 is (9 does
// not divide K).
//
// The program reads, on standard input, the zero sets left by `fuglede_36q_delsarte.py` (bit i
// for the i-th divisor d >= 3, d != 4, of N, in increasing order), in increasing order, and
// decides for each, by a complete branch and bound search, whether the graph has a K-clique. A
// clique can be taken to contain 0 (translation) and N/d, for d the largest order among its other
// elements (a unit maps an element of order d to N/d); the other elements then have order at most
// d. A superset of a zero set with a clique has one too. A search that passes `limit` nodes is
// left undecided and counted on the side of a clique. It prints the minimal zero sets with a
// clique and the undecided ones: the zero sets that step 2 (`fuglede_36q_realise.py`) must rule
// out.
//
//   g++ -O2 -std=c++17 -o /tmp/f36q scripts/fuglede_36q_cliques.cpp
//   python scripts/fuglede_36q_delsarte.py --q 5 | /tmp/f36q 5 300000000
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <numeric>
#include <vector>

static int Q = 5, N = 180, K = 15;
static const int MAXN = 256;
// A set of residues as four 64-bit words (portable; no compiler extension).
struct Set {
  uint64_t w[4] = {0, 0, 0, 0};
  void set(int i) { w[i >> 6] |= uint64_t(1) << (i & 63); }
  void reset(int i) { w[i >> 6] &= ~(uint64_t(1) << (i & 63)); }
  void reset() { w[0] = w[1] = w[2] = w[3] = 0; }
  bool any() const { return w[0] | w[1] | w[2] | w[3]; }
  int count() const {
    return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]) +
           __builtin_popcountll(w[3]);
  }
  int first() const {
    for (int k = 0; k < 4; k++)
      if (w[k]) return 64 * k + __builtin_ctzll(w[k]);
    return -1;
  }
  Set operator&(const Set& o) const {
    Set r;
    for (int k = 0; k < 4; k++) r.w[k] = w[k] & o.w[k];
    return r;
  }
  Set& operator&=(const Set& o) {
    for (int k = 0; k < 4; k++) w[k] &= o.w[k];
    return *this;
  }
  Set operator~() const {
    Set r;
    for (int k = 0; k < 4; k++) r.w[k] = ~w[k];
    return r;
  }
};

static std::vector<int> divs;  // divisors > 1, excluding 2 and 4
static Set adj[MAXN];

static int ord(int x) { return N / std::gcd(x, N); }

// Is there a clique of `need` more vertices inside `cand`?
static long nodes = 0, limit = 0;
static bool aborted = false;
static bool clique(Set cand, int need) {
  if (++nodes > limit) {
    aborted = true;
    return false;
  }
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

int main(int argc, char** argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: f36q q limit < zero-sets\n");
    return 1;
  }
  Q = atoi(argv[1]);
  N = 36 * Q;
  K = 3 * Q;
  limit = atol(argv[2]);
  for (int d = 3; d <= N; d++)
    if (N % d == 0 && d != 4) divs.push_back(d);
  int m = divs.size();
  std::vector<int> found, unknown;
  long checked = 0, total = 0;
  int mask;
  while (scanf("%d", &mask) == 1) {
    total++;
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
    bool c = false;
    nodes = 0;
    aborted = false;
    for (int j = m - 1; j >= 0 && !c; j--) {
      if (!(mask >> j & 1)) continue;
      int v = N / divs[j];
      Set cand = adj[0] & adj[v];
      for (int x = 0; x < N; x++) {
        int o = ord(x), oj = -1;
        for (int t = 0; t < m; t++)
          if (divs[t] == o) oj = t;
        if (oj > j) cand.reset(x);
      }
      cand.reset(v);
      c = clique(cand, K - 2);
    }
    if (c) found.push_back(mask);
    else if (aborted) unknown.push_back(mask);
  }
  printf("N = %d, K = %d: %ld zero sets read, %ld searched, %zu with a %d-clique, %zu undecided\n",
         N, K, total, checked, found.size(), K, unknown.size());
  std::vector<int> out;
  for (int f : found) {
    bool isMin = true;
    for (int g : found)
      if (g != f && (g & f) == g) { isMin = false; break; }
    if (isMin) out.push_back(f);
  }
  printf("minimal ones: %zu\n", out.size());
  for (int u : unknown) out.push_back(u);
  for (size_t i = 0; i < out.size(); i++) {
    printf("%s", i < out.size() - unknown.size() ? "clique " : "undecided ");
    bool first = true;
    for (int j = 0; j < m; j++)
      if (out[i] >> j & 1) { printf(first ? "%d" : ",%d", divs[j]); first = false; }
    printf("\n");
  }
}
