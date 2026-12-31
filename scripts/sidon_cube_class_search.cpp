// Complete search for Sidon sets, in the sense of Babai and Sos (a + b = c + d only when
// {a, b} = {c, d}, or a = b and c = d), in G = (Z/8)^3 with a given list of class sizes: m_x
// elements in the class x of G modulo 2G, x = (x0 mod 2) + 2 (x1 mod 2) + 4 (x2 mod 2).
//
//   g++ -O2 -march=native -o sidon_cube_class_search scripts/sidon_cube_class_search.cpp
//   sidon_cube_class_search est  m_0 .. m_7 [dives] [seed]
//       estimate of the number of nodes of the search by random dives (Knuth, Estimating the
//       efficiency of backtrack programs, Math. Comp. 29 (1975) 121-136)
//   sidon_cube_class_search full m_0 .. m_7 [first count [split]]
//       the whole search; with first and count, only the branches first .. first + count - 1,
//       a branch being a partial set of `split` elements (6 by default); with split given, one
//       line "B index nodes sets" per finished branch, and "S elements" when it holds a set
//   environment: RULE=1 takes the second rule below; ALLSETS=1 prints every set found, on a
//       line "A elements"; PREFIX="z z .." puts these elements in the set at the start
//
// Normal form. The classes 0, e_1, e_2, e_3 must not be empty, and the set contains 0, e_1,
// e_2, e_3: if s_0, .., s_3 are elements of these four classes, the matrix M with columns
// s_i - s_0 is the identity modulo 2, and x -> M^-1 (x - s_0) keeps every class and sends
// s_0, .., s_3 to 0, e_1, e_2, e_3. An element x0 + 8 x1 + 64 x2 is written as one number.
//
// Search. A node is a partial set P. It keeps the set of forbidden elements: z is forbidden
// when z - p is a difference of two elements of P for some p in P, or 2 z = p + p' for two
// different p, p' in P, or z is in P; the other z are exactly those for which P + z is Sidon.
// A node chooses one class that still needs elements and branches on its next element in
// increasing order (so each set is met once); a node stops when some class has fewer free
// elements than it still needs. The class chosen has the fewest free elements that can come
// next (rule 0), or the fewest free elements per element still needed (rule 1).
//
// Bitsets: an element is bit x0 of byte x1 of word x2, so adding a fixed element rotates the
// bits in each byte, the bytes in each word, and the words.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
struct BS { u64 w[8]; };
static const u64 LO = 0x0101010101010101ULL;
static inline BS tr(const BS &a, int s) { // translate the set by s
  int s0 = s & 7, s1 = (s >> 3) & 7, s2 = s >> 6; BS r;
  u64 mh = (0xFFULL << s0 & 0xFF) * LO, ml = (0xFFULL >> (8 - s0)) * LO; // s0 = 0: ml = 0xFF>>8 = 0
  for (int i = 0; i < 8; i++) { u64 v = a.w[i];
    if (s0) v = ((v << s0) & mh) | ((v >> (8 - s0)) & ml);
    if (s1) v = (v << (8 * s1)) | (v >> (64 - 8 * s1));
    r.w[(i + s2) & 7] = v; }
  return r;
}
static inline void orr(BS &a, const BS &b) { for (int i = 0; i < 8; i++) a.w[i] |= b.w[i]; }
static inline bool tst(const BS &a, int z) { return (a.w[z >> 6] >> (z & 63)) & 1; }
static inline void setb(BS &a, int z) { a.w[z >> 6] |= 1ULL << (z & 63); }
static inline int addE(int a, int b) { return ((a + b) & 7) | ((((a >> 3) + (b >> 3)) & 7) << 3) | ((((a >> 6) + (b >> 6)) & 7) << 6); }
static inline int negE(int a) { return ((8 - (a & 7)) & 7) | (((8 - ((a >> 3) & 7)) & 7) << 3) | (((8 - (a >> 6)) & 7) << 6); }
BS clsMask[8], tors; // tors = {0,4}^3
int m[8], need[8], lastEl[8], P[32], np; unsigned char cnt[512];
BS forb[33], used[33];
u64 nodes = 0, found = 0; int best = 0; vector<int> bestSet, firstFound;
mt19937_64 rng(1); int RULE = 0, ALLSETS = 0;
static inline int clsOf(int a) { return (a & 1) | ((a >> 3) & 1) << 1 | ((a >> 6) & 1) << 2; }
void addEl(int s) {
  BS f = forb[np], u = used[np], nw; memset(&nw, 0, sizeof nw);
  for (int i = 0; i < np; i++) { int d = addE(s, negE(P[i])), e = negE(d); cnt[d]++; cnt[e]++; setb(nw, d); setb(nw, e); }
  orr(u, nw);
  for (int i = 0; i < np; i++) { orr(f, tr(nw, P[i]));
    int w = addE(s, P[i]); if (clsOf(w) == 0) { int z0 = ((w & 7) >> 1) | ((((w >> 3) & 7) >> 1) << 3) | (((w >> 6) >> 1) << 6); orr(f, tr(tors, z0)); } }
  orr(f, tr(u, s)); setb(f, s);
  P[np++] = s; forb[np] = f; used[np] = u;
}
void remEl() { int s = P[--np]; for (int i = 0; i < np; i++) { int d = addE(s, negE(P[i])); cnt[d]--; cnt[negE(d)]--; } }
// the class to branch on and its candidates; -1: some class cannot be filled; -2: the set is complete
int pickClass(int *cand, int &nc) {
  int bx = -2, bc = 1 << 30; const BS &f = forb[np]; double bk = 1e300; int effOf[8];
  for (int x = 0; x < 8; x++) if (need[x] > 0) { int c = 0, l = lastEl[x];
      for (int i = 0; i < 8; i++) { u64 v = clsMask[x].w[i] & ~f.w[i];
        if (l >= 0) { if (i < (l >> 6)) v = 0; else if (i == (l >> 6)) v &= ((l & 63) == 63 ? 0 : ~0ULL << ((l & 63) + 1)); }
        c += __builtin_popcountll(v); }
      if (c < need[x]) return -1;
      int eff = c - (need[x] - 1); effOf[x] = eff;
      double key = RULE ? (double)c / need[x] : eff;
      if (key < bk) { bk = key; bx = x; } }
  if (bx < 0) return bx;
  bc = effOf[bx];
  nc = 0; int l = lastEl[bx];
  for (int i = 0; i < 8 && nc < bc; i++) { u64 v = clsMask[bx].w[i] & ~f.w[i];
    if (l >= 0) { if (i < (l >> 6)) v = 0; else if (i == (l >> 6)) v &= ((l & 63) == 63 ? 0 : ~0ULL << ((l & 63) + 1)); }
    while (v && nc < bc) { cand[nc++] = i * 64 + __builtin_ctzll(v); v &= v - 1; } }
  return bx;
}
int splitLevel = 6; long long firstBr = 0, countBr = -1, brIndex = 0; bool inBranch = false, perBranch = false;
void dfs() {
  if (np == splitLevel && !inBranch) { long long b = brIndex++; if (b < firstBr || (countBr >= 0 && b >= firstBr + countBr)) return;
    u64 n0 = nodes, f0 = found; inBranch = true; dfs(); inBranch = false;
    if (perBranch) { printf("B %lld %llu %llu\n", b, nodes - n0, found - f0); if (found > f0) { printf("S"); for (int z : firstFound) printf(" %d", z); printf("\n"); } fflush(stdout); }
    return; }
  nodes++; if (np > best) { best = np; bestSet.assign(P, P + np); }
  int cand[512], nc; int x = pickClass(cand, nc); if (x == -1) return;
  if (x == -2) { if (!found) firstFound.assign(P, P + np); found++; if (ALLSETS) { printf("A"); for (int i = 0; i < np; i++) printf(" %d", P[i]); printf("\n"); } return; }
  int sv = lastEl[x];
  for (int i = 0; i < nc; i++) { int z = cand[i]; addEl(z); need[x]--; lastEl[x] = z; dfs(); need[x]++; remEl(); }
  lastEl[x] = sv;
}
double dive(vector<double> &lev) {
  double w = 1, tot = 1; int d0 = np; vector<pair<int,int>> undo; int cand[512], nc;
  while (true) { int x = pickClass(cand, nc); if (x < 0 || nc == 0) break;
    w *= nc; tot += w; if ((int)lev.size() <= np + 1) lev.resize(np + 2, 0); lev[np + 1] += w;
    int z = cand[rng() % nc]; addEl(z); need[x]--; undo.push_back({x, lastEl[x]}); lastEl[x] = z; }
  while (np > d0) { remEl(); auto u = undo.back(); undo.pop_back(); need[u.first]++; lastEl[u.first] = u.second; }
  return tot;
}
int main(int argc, char **argv) {
  if (argc < 10) { fprintf(stderr, "usage: sidon_cube_class_search est|full m_0 .. m_7 [a] [b [split]]\n"); return 1; }
  string mode = argv[1]; int tot = 0;
  memset(clsMask, 0, sizeof clsMask); memset(&tors, 0, sizeof tors);
  for (int a = 0; a < 512; a++) { setb(clsMask[clsOf(a)], a); if (addE(a, a) == 0) setb(tors, a); }
  for (int x = 0; x < 8; x++) { m[x] = atoi(argv[2 + x]); need[x] = m[x]; lastEl[x] = -1; tot += m[x]; }
  long long a = argc > 10 ? atoll(argv[10]) : -1, b = argc > 11 ? atoll(argv[11]) : -1;
  memset(&forb[0], 0, sizeof(BS)); memset(&used[0], 0, sizeof(BS)); np = 0;
  int fx[4] = {0, 1, 2, 4}, fr[4] = {0, 1, 8, 64};
  for (int i = 0; i < 4; i++) { if (m[fx[i]] < 1) { fprintf(stderr, "class %d needs m >= 1\n", fx[i]); return 1; }
    if (tst(forb[np], fr[i])) { printf("normalised elements clash\n"); return 0; } addEl(fr[i]); need[fx[i]]--; }
  if (getenv("RULE")) RULE = atoi(getenv("RULE"));
  if (getenv("ALLSETS")) ALLSETS = 1;
  if (getenv("PREFIX")) { // elements forced into the set (a control: the completions of a known set)
    stringstream ss(getenv("PREFIX")); int z; while (ss >> z) { if (tst(forb[np], z)) { printf("prefix clashes at %d\n", z); return 0; } addEl(z); need[clsOf(z)]--; if (need[clsOf(z)] < 0) { printf("prefix exceeds class size\n"); return 0; } } }
  if (argc > 12) { splitLevel = atoi(argv[12]); perBranch = true; }
  if (mode == "full") { if (a >= 0) { firstBr = a; countBr = b; } dfs();
    printf("target %d [%s %s %s %s %s %s %s %s] branches %lld..%lld of %lld: nodes %llu, sets found %llu, deepest %d\n", tot, argv[2], argv[3], argv[4], argv[5], argv[6], argv[7], argv[8], argv[9], firstBr, countBr < 0 ? brIndex - 1 : firstBr + countBr - 1, brIndex, nodes, found, best);
    if (found) { printf("first set:"); for (int z : firstFound) printf(" %d", z); printf("\n"); } }
  else { if (a < 0) a = 1000; if (b >= 0) rng.seed(b); vector<double> lev; double s = 0, s2 = 0;
    for (long long i = 0; i < a; i++) { double e = dive(lev); s += e; s2 += e * e; }
    double mean = s / a, sd = sqrt(max(0.0, s2 / a - mean * mean) / a);
    printf("[%s %s %s %s %s %s %s %s] estimated nodes %.3g (+- %.2g) from %lld dives\n", argv[2], argv[3], argv[4], argv[5], argv[6], argv[7], argv[8], argv[9], mean, sd, a); }
}
