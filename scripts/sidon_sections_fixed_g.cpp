// For one quadratic g, all quadratic h such that the section (x, g(z), y, h(z)), z = (x, y), of
// W2(F_q) x F_q x F_q (q = 2^a) is a Sidon set, with no symmetry assumed. The setting is that of
// scripts/sidon_sections_kernel.cpp. Used for the note notes/problems/green31-sidon-open-region.md.
// Search, not proof.
//
// Build:  g++ -O3 -march=native -fopenmp -o out/sidon_sections_fixed_g scripts/sidon_sections_fixed_g.cpp
// Use:    out/sidon_sections_fixed_g a [c t i j]...
//           a = 2, 3, 4. g is the sum of c x^(2^i + 2^j) (t = 0), c y^(2^i + 2^j) (t = 1) and
//           c x^(2^i) y^(2^j) (t = 2), with c an integer whose bits are the coordinates in F_2[X]
//           modulo POLY[a]. The default is g = y^3 (1 1 0 1).
//           2: no h; 3: 2 spaces, which are 336 h; 4: no h, in seconds.
//
// Method. Let C1(z1, z2) = x1 x2 + B_g(z1, z2), with B_g the polarisation. The program needs the rank
// property: C1(z1, .) has rank a over F_2 for x1 != 0, and exactly a - 1 for x1 = 0, z1 != 0. Then
// the section is a Sidon set exactly when, for every nonzero linear form f on F_2^a and every
// linear form mu on F_2^a, the bilinear form f(B_h) + mu(C1) on F_2^(2a) is nondegenerate. So the
// spaces W = {f(B_h)} wanted are the spaces of dimension a of alternating forms whose nonzero
// elements w are all "good": w + mu(C1) is nondegenerate for every mu. The program lists the good w
// among all 2^(a (2a - 1)) alternating forms (w is good exactly when, for each z != 0, the row
// w(z, .) is none of the rows mu(C1(z, .))), then counts the spaces they contain. Each space of
// dimension a gives |GL_a(F_2)| choices of B_h.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
typedef uint32_t u32;
static const int POLY[] = {0, 3, 7, 11, 19};
static int a, q;
static int mul(int u, int v) {
  int r = 0;
  for (; v; v >>= 1) { if (v & 1) r ^= u; u <<= 1; if (u & q) u ^= POLY[a]; }
  return r;
}
static int frob(int u, int i) { while (i--) u = mul(u, u); return u; }
struct Term { int c, t, i, j; };
static vector<char> good;
// ordered bases of the spaces of dimension a made of good forms and 0; span holds the space so far
static void bases(vector<u32> &span, const vector<u32> &cand, int dim, vector<uint64_t> &count) {
  for (u32 x : cand) {
    count[dim + 1]++;
    size_t n = span.size();
    for (size_t s = 0; s < n; s++) span.push_back(span[s] ^ x);
    if (dim + 1 < a) {
      vector<u32> next; // y + s good for every s in the span, so y is outside the span
      for (u32 y : cand) {
        bool ok = true;
        for (u32 s : span) if (!good[y ^ s]) { ok = false; break; }
        if (ok) next.push_back(y);
      }
      bases(span, next, dim + 1, count);
    }
    span.resize(n);
  }
}
int main(int argc, char **argv) {
  if (argc < 2 || (argc - 2) % 4 || (a = atoi(argv[1])) < 2 || a > 4) {
    fprintf(stderr, "use: sidon_sections_fixed_g a [c t i j]...   (a = 2, 3, 4)\n");
    return 2;
  }
  q = 1 << a;
  vector<Term> g;
  for (int k = 2; k < argc; k += 4) g.push_back({atoi(argv[k]), atoi(argv[k + 1]), atoi(argv[k + 2]), atoi(argv[k + 3])});
  if (g.empty()) g.push_back({1, 1, 0, 1});
  const int d = 2 * a, N = 1 << d, n = d * (d - 1) / 2;
  auto C1 = [&](int z1, int z2) {
    int x1 = z1 & (q - 1), y1 = z1 >> a, x2 = z2 & (q - 1), y2 = z2 >> a, r = mul(x1, x2);
    for (const Term &m : g) {
      int u1 = m.t == 1 ? y1 : x1, u2 = m.t == 1 ? y2 : x2, v1 = m.t == 0 ? x1 : y1, v2 = m.t == 0 ? x2 : y2;
      r ^= mul(m.c, mul(frob(u1, m.i), frob(v2, m.j)) ^ mul(frob(u2, m.i), frob(v1, m.j)));
    }
    return r;
  };
  // rank property, and the rows mu(C1(z, .)) as d-bit integers
  vector<char> bad((size_t)N * N, 0);
  for (int z = 1; z < N; z++) {
    int kill = 0;
    for (int mu = 0; mu < q; mu++) {
      int row = 0;
      for (int j = 0; j < d; j++) row |= (__builtin_popcount(mu & C1(z, 1 << j)) & 1) << j;
      bad[(size_t)z * N + row] = 1;
      kill += row == 0;
    }
    if (kill != (z & (q - 1) ? 1 : 2)) { printf("g does not have the rank property\n"); return 1; }
  }
  good.assign((size_t)1 << n, 0);
  #pragma omp parallel for schedule(dynamic, 65536)
  for (u32 w = 1; w < (1u << n); w++) {
    int row[8] = {0}, b = 0;
    for (int i = 0; i < d; i++) for (int j = 0; j < i; j++, b++) if (w >> b & 1) { row[i] |= 1 << j; row[j] |= 1 << i; }
    int z = 0, r = 0;
    bool ok = true;
    for (int k = 1; k < N && ok; k++) { int t = __builtin_ctz(k); z ^= 1 << t; r ^= row[t]; ok = !bad[(size_t)z * N + r]; }
    good[w] = ok;
  }
  vector<u32> all;
  for (u32 w = 1; w < (1u << n); w++) if (good[w]) all.push_back(w);
  printf("q = %d: %zu good forms among 2^%d\n", q, all.size(), n);
  vector<uint64_t> count(a + 1, 0);
  vector<u32> span(1, 0);
  bases(span, all, 0, count);
  for (int k = 1; k <= a; k++) {
    uint64_t per = 1; // ordered bases of one space of dimension k
    for (int i = 0; i < k; i++) per *= (1ull << k) - (1ull << i);
    printf("spaces of dimension %d: %llu\n", k, (unsigned long long)(count[k] / per));
  }
  printf("RESULT polarisations B_h that give a Sidon set: %llu\n", (unsigned long long)count[a]);
}
