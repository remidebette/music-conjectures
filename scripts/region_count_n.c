// Count the regions of a note grid up to translation (N itself, not m * N), with two
// statistics: the spread of the values and the number of independent loops.
//
// The note of the cell (a, b) is SA * a + SB * b on a note clock of M notes; give each cell the whole
// number f = SA * a + SB * b. The cells of a region have different notes, so different f, and
// each region has exactly one translate whose least f sits at the cell (0, 0): the search grows
// connected sets from (0, 0) through cells with f > 0 only (Redelmeier's method, as in
// scripts/region_count.cpp, which counts the m translates holding the origin instead). So this
// is about m times faster than region_count.cpp and prints N directly.
//
// Statistics, for each region:
//   e     = (largest f) - (least f) + 1 - M, the number of values missing in between
//           (for steps 1 and 2 the proof in notes/problems/mo-92966.md shows e = 2k);
//   loops = (edges of the grid inside the region) - (M - 1), its cycle rank.
// Patterns: 0 square (four neighbours), 1 hexagonal (six: adds (1, 1) and (-1, -1)).
//
// Build and run (binaries go in out/, which git ignores); plain C, so any C compiler will do,
// including the clang of the Lean toolchain (`leanc`), which has no C headers:
//     g++ -O2 -x c++ -o out/region_count_n scripts/region_count_n.c
//   (gcc needs it read as C++: as C it refuses tables sized by constants at file scope;
//    clang takes it as C)
//     leanc -O2 -o out/region_count_n.exe scripts/region_count_n.c
//     out/region_count_n 12 4 3 0          # 747, the square Tonnetz
//     out/region_count_n M SA SB PATTERN [hist]
// With "hist" it also prints the counts by e and by loops (the joint table).
// Enumeration, not a proof.
#if defined(__has_include) && !__has_include(<stdio.h>)
/* no C headers (e.g. the clang shipped with Lean's toolchain): declare what is used */
int printf(const char *, ...); int atoi(const char *); int strcmp(const char *, const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif
int M, SA, SB, PAT, HIST;
const int OFF = 96, W = 192;
inline int enc(int a, int b) { return (a + OFF) * W + (b + OFF); }
inline int fval(int v) { int a = v / W - OFF, b = v % W - OFF; return SA * a + SB * b; }
inline int note(int v) { int f = fval(v) % M; return f < 0 ? f + M : f; }
int nb(int v, int *out) {
  int a = v / W - OFF, b = v % W - OFF, n = 0;
  out[n++] = enc(a + 1, b); out[n++] = enc(a - 1, b); out[n++] = enc(a, b + 1); out[n++] = enc(a, b - 1);
  if (PAT == 1) { out[n++] = enc(a + 1, b + 1); out[n++] = enc(a - 1, b - 1); }
  return n;
}
static char seen[W * W], inreg[W * W]; static char used[256]; static int U[1 << 16];
unsigned long long total = 0;
// hist[e][loops]
static unsigned long long hist[512][256];
void rec(int size, int idx, int ulen, int maxf, int loops) {
  if (size == M) { total++; if (HIST) hist[maxf + 1 - M][loops]++; return; }
  for (int i = idx; i < ulen; i++) {
    int v = U[i], o = note(v); if (used[o]) continue;
    used[o] = 1; inreg[v] = 1;
    int out[6], n = nb(v, out), add = 0, inside = 0;
    for (int j = 0; j < n; j++) {
      if (inreg[out[j]]) inside++;
      if (!seen[out[j]] && fval(out[j]) > 0) { seen[out[j]] = 1; U[ulen + add++] = out[j]; }
    }
    int f = fval(v);
    rec(size + 1, i + 1, ulen + add, f > maxf ? f : maxf, loops + inside - 1);
    for (int j = 0; j < add; j++) seen[U[ulen + j]] = 0;
    used[o] = 0; inreg[v] = 0;
  }
}
int main(int c, char **v) {
  if (c < 5) { printf("usage: M SA SB PATTERN [hist]\n"); return 1; }
  M = atoi(v[1]); SA = atoi(v[2]); SB = atoi(v[3]); PAT = atoi(v[4]); HIST = c > 5 && !strcmp(v[5], "hist");
  if (M > 90) { printf("M too large for the grid\n"); return 1; }
  int o = enc(0, 0); seen[o] = 1; U[0] = o;
  // the root: f = 0, note 0
  used[0] = 1; inreg[o] = 1;
  int out[6], n = nb(o, out), add = 0;
  for (int j = 0; j < n; j++) if (!seen[out[j]] && fval(out[j]) > 0) { seen[out[j]] = 1; U[1 + add++] = out[j]; }
  rec(1, 1, 1 + add, 0, 0);
  printf("%d notes (%d,%d) pattern %d: N = %llu regions up to translation\n", M, SA, SB, PAT, total);
  if (HIST) {
    printf("by e:"); for (int e = 0; e < 512; e++) { unsigned long long s = 0; for (int l = 0; l < 256; l++) s += hist[e][l]; if (s) printf(" %d:%llu", e, s); } printf("\n");
    printf("by loops:"); for (int l = 0; l < 256; l++) { unsigned long long s = 0; for (int e = 0; e < 512; e++) s += hist[e][l]; if (s) printf(" %d:%llu", l, s); } printf("\n");
    for (int e = 0; e < 512; e++) { int any = 0; for (int l = 0; l < 256; l++) if (hist[e][l]) any = 1; if (!any) continue;
      printf("  e=%d:", e); for (int l = 0; l < 256; l++) if (hist[e][l]) printf(" %d:%llu", l, hist[e][l]); printf("\n"); }
  }
}
