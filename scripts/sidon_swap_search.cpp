// Search for a Sidon set (in the sense of Babai and Sos) of a fixed size N in (Z/8)^k by swap
// moves: keep N elements, count the forbidden coincidences of sums, and repeatedly replace an
// element involved in one by the element that leaves the fewest, with a tabu list.
//
// Usage: swap K N SECONDS SEED [TABU] [MODE]   (prints the set when the count reaches 0)
//        MODE 1 (default) takes out a random element among those in a coincidence, MODE 0 the worst one.
// Build: g++ -O3 -march=native -o swap scripts/sidon_swap_search.cpp
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <ctime>
#include <algorithm>
using namespace std;
int K, G, MASK;                      // elements: 4 bits per coordinate, value 0..7
static inline int add(int a, int b) { return (a + b) & MASK; }
vector<int> elems;                   // all group elements
vector<int> idx;                     // packed -> index or -1
int main(int argc, char** argv) {
  if (argc < 5) { fprintf(stderr, "usage: swap K N SECONDS SEED [TABU]\n"); return 2; }
  K = atoi(argv[1]); int N = atoi(argv[2]); double secs = atof(argv[3]);
  unsigned seed = atoi(argv[4]); int tabuLen = argc > 5 ? atoi(argv[5]) : 10; int mode = argc > 6 ? atoi(argv[6]) : 1;
  MASK = 0; for (int i = 0; i < K; i++) MASK |= 7 << (4 * i);
  G = 1; for (int i = 0; i < K; i++) G *= 8;
  elems.resize(G); idx.assign(1 << (4 * K), -1);
  for (int g = 0; g < G; g++) { int p = 0, t = g; for (int i = 0; i < K; i++) { p |= (t % 8) << (4 * i); t /= 8; } elems[g] = p; idx[p] = g; }
  // sum table on indices would be G*G: use packed arithmetic and idx.
  mt19937 rng(seed);
  vector<int> S;                     // indices; S[0] = 0 is kept
  vector<char> in(G, 0);
  vector<int> pc(G, 0), dc(G, 0);    // per sum: pairs of two different elements, doubles
  vector<int> tabu(G, 0);
  auto sumIdx = [&](int a, int b) { return idx[add(elems[a], elems[b])]; };
  // cost of a sum: C(p,2) + p*d
  long cost = 0;
  auto delta = [&](int v) {          // added cost if v joins S
    long c = pc[sumIdx(v, v)];
    for (int a : S) { int s = sumIdx(v, a); c += pc[s] + dc[s]; }
    return c;
  };
  auto insert = [&](int v) {
    cost += delta(v);
    dc[sumIdx(v, v)]++;
    for (int a : S) pc[sumIdx(v, a)]++;
    S.push_back(v); in[v] = 1;
  };
  auto removeAt = [&](int pos) {
    int v = S[pos]; S[pos] = S.back(); S.pop_back(); in[v] = 0;
    dc[sumIdx(v, v)]--;
    for (int a : S) pc[sumIdx(v, a)]--;
    cost -= delta(v);
  };
  insert(0);
  while ((int)S.size() < N) {        // greedy start: best of 30 random candidates
    int best = -1; long bd = 1e18;
    for (int t = 0; t < 30; t++) { int v = rng() % G; if (in[v]) continue; long d = delta(v); if (d < bd) { bd = d; best = v; } }
    if (best >= 0) insert(best);
  }
  clock_t t0 = clock(); long it = 0, bestCost = cost;
  vector<long> inv(N);
  while (cost > 0 && (double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
    it++;
    // involvement of each element (not 0): cost it removes
    int pos = -1; long bi = -1; int ties = 0;
    for (int p = 1; p < (int)S.size(); p++) {
      int v = S[p]; long c = 0;
      // cost carried by v = delta(v) computed with v removed; cheap estimate: sums of v
      int s2 = sumIdx(v, v); c += pc[s2];
      for (int a : S) if (a != v) { int s = sumIdx(v, a); c += (pc[s] - 1) + dc[s]; }
      if (c > bi) { bi = c; pos = p; ties = 1; }
      else if (c == bi && (int)(rng() % ++ties) == 0) pos = p;
    }
    if (mode == 1) {                 // a random element among those in a coincidence
      vector<int> bad;
      for (int p = 1; p < (int)S.size(); p++) {
        int v = S[p]; bool b = pc[sumIdx(v, v)] > 0;
        for (int a : S) if (!b && a != v) { int s = sumIdx(v, a); b = pc[s] > 1 || dc[s] > 0; }
        if (b) bad.push_back(p);
      }
      if (!bad.empty()) pos = bad[rng() % bad.size()];
    }
    if (rng() % 100 < 3) pos = 1 + rng() % (S.size() - 1);   // noise
    int out = S[pos]; removeAt(pos); tabu[out] = it + tabuLen + rng() % 5;
    int best = -1; long bd = 1e18; ties = 0;
    for (int v = 1; v < G; v++) {
      if (in[v] || tabu[v] > it) continue;
      long d = pc[sumIdx(v, v)]; 
      for (int a : S) { int s = sumIdx(v, a); d += pc[s] + dc[s]; if (d > bd) break; }
      if (d < bd) { bd = d; best = v; ties = 1; }
      else if (d == bd && (int)(rng() % ++ties) == 0) best = v;
    }
    insert(best);
    if (cost < bestCost) { bestCost = cost; fprintf(stderr, "it %ld cost %ld\n", it, cost); }
  }
  printf("K=%d N=%d seed=%u iterations=%ld final=%ld best=%ld\n", K, N, seed, it, cost, bestCost);
  if (cost == 0) {
    printf("FOUND:");
    sort(S.begin(), S.end());
    for (int v : S) { printf(" "); for (int i = 0; i < K; i++) printf("%d", (elems[v] >> (4 * i)) & 7); }
    printf("\n");
  }
  return cost == 0 ? 0 : 1;
}
