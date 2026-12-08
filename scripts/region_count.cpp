// Count the connected fundamental domains of a note grid that hold the origin vertex (one copy
// of each domain up to the group). The fast companion of scripts/periodic_swaps.py, for cases
// too large for it: no domain is stored. Each connected set holding the origin is met once
// (Redelmeier's method for polyominoes, D. H. Redelmeier, "Counting polyominoes: yet another
// attack", Discrete Mathematics 36 (1981), pp. 191-203, as usually described; the paper was
// not read here): at each step a vertex of the list of untried neighbours is taken or given up
// for good; a vertex whose orbit is already held is given up.
//
// The note of the place (a, b) is SA * a + SB * b on a note clock of M notes. Patterns: 0 square (four
// neighbours), 1 hex (six), 2 triangle (two triangles per place joined by a side: on 12 notes
// with steps 4 and 3 the 24 triads joined by P, L and R).
//
// Build and run:
//     g++ -O2 -o out/region_count scripts/region_count.cpp
//     out/region_count 12 4 3 2          # 1402584: the regions of 24 triads, each triad once
//     out/region_count M SA SB PATTERN [seconds before giving up, default 600]
// Enumeration, not a proof.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <ctime>
#include <cstdint>
using namespace std;
int M, SA, SB, PAT, K, NORB; const int OFF = 40, W = 80;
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
static char seen[W * W * 2]; static char used[64]; static int U[4096]; unsigned long long total = 0; time_t t0; int limit;
void rec(int size, int idx, int ulen) {
  if (size == K) { total++; if ((total & 0xFFFFFFF) == 0) { fprintf(stderr, "%llu after %lds\n", total, (long)(time(0) - t0)); if (time(0) - t0 > limit) { printf("stopped at %llu\n", total); exit(0); } } return; }
  for (int i = idx; i < ulen; i++) {
    int v = U[i], o = orbit(v); if (used[o]) continue;
    used[o] = 1; int out[6], n = nb(v, out), add = 0;
    for (int j = 0; j < n; j++) if (!seen[out[j]]) { seen[out[j]] = 1; U[ulen + add++] = out[j]; }
    rec(size + 1, i + 1, ulen + add);
    for (int j = 0; j < add; j++) seen[U[ulen + j]] = 0;
    used[o] = 0;
  }
}
int main(int c, char **v) {
  M = atoi(v[1]); SA = atoi(v[2]); SB = atoi(v[3]); PAT = atoi(v[4]); limit = c > 5 ? atoi(v[5]) : 600;
  K = M * (PAT == 2 ? 2 : 1); t0 = time(0);
  int o = enc(0, 0, 0); seen[o] = 1; U[0] = o; rec(0, 0, 1);
  printf("%d notes (%d,%d) pattern %d: %llu domains holding the origin\n", M, SA, SB, PAT, total);
}
