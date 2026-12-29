// The hypothesis of `CrossingProperty.backbiteLinked_of_hub` (MusicConjectures/Paths/BackbiteSpread.lean) on small graphs.
// (Enumeration, not a Lean proof.)
//
// For each graph whose Hamiltonian paths all have a crossing: is there a Hamiltonian cycle D (a "hub") such that, for every
// Hamiltonian path with at least 7 steps out of D and every longest stretch T it has in common with D, at most MOVES
// backbites that never cut T lead to a path with a crossing that leaves T whole? This implies the Lean hypothesis (which
// asks it for one longest stretch, and allows any backbites as long as T is there at the end).
//
// Build:  g++ -O3 -march=native -std=c++20 -pthread scripts/backbite_hub.cpp -o backbite_hub
// Usage:  geng -c -q 9 | ./backbite_hub MOVES [all] [one]   graphs in graph6 (nauty), at most 12 vertices
//         ./backbite_hub MOVES pads                      the 12 notes on hexagonal pads (steps 3, 4, 7)
//   all: every graph; without it, only those where Ore's degree condition fails.
//   one: stop at the first hub of each graph (much faster), so whether every cycle is a hub is not known.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned long long U;
typedef vector<unsigned> Graph;  // neighbours as bits
static int MOVES = 0;
static bool ONE = false;
static const int FAR = 7;  // up to 6 steps out of D the Lean proof needs no hypothesis

struct Path { signed char v[12]; unsigned cuts; };  // bit i of cuts: a crossing between places i and i+1
struct Result { bool cross = true, ore = true, any = false, all = true; size_t paths = 0, cycles = 0, hubs = 0; int least = 99; };

template <class T> static unsigned crossings(int n, const Graph& a, const T& v) {
  unsigned c = 0;
  for (int i = 0; i + 1 < n; i++)
    if ((a[v[0]] >> v[i + 1] & 1) && (a[v[n - 1]] >> v[i] & 1)) c |= 1u << i;
  return c;
}

// From p, by at most MOVES backbites that keep the places i..j together: is every crossing met inside them?
static bool stuck(int n, const Graph& a, const Path& p, int i, int j) {
  typedef array<signed char, 13> Q;  // entry 12: where the stretch starts
  auto pack = [&](const Q& q) { U f = 0; for (int k = 0; k < n; k++) f = f << 4 | q[k]; return f; };
  const int len = j - i;
  Q s{};
  for (int k = 0; k < n; k++) s[k] = p.v[k];
  s[12] = i;
  vector<Q> cur{s}, next;
  unordered_set<U> seen{pack(s)};
  for (int r = 0; r < MOVES && !cur.empty(); r++) {
    next.clear();
    for (auto& q : cur) {
      const int lo = q[12];
      auto good = [&](const Q& w) {
        if (!seen.insert(pack(w)).second) return false;
        if (crossings(n, a, w) & ~(((1u << len) - 1) << w[12])) return true;
        next.push_back(w);
        return false;
      };
      for (int t = 2; t < n; t++) if (a[q[0]] >> q[t] & 1) {
        if (t - 1 >= lo && t - 1 < lo + len) continue;
        Q w = q;
        for (int k = 0; k < t; k++) w[k] = q[t - 1 - k];
        if (lo < t) w[12] = t - 1 - (lo + len);
        if (good(w)) return false;
      }
      for (int t = 0; t < n - 2; t++) if (a[q[n - 1]] >> q[t] & 1) {
        if (t >= lo && t < lo + len) continue;
        Q w = q;
        for (int k = t + 1; k < n; k++) w[k] = q[n + t - k];
        if (lo > t) w[12] = n + t - (lo + len);
        if (good(w)) return false;
      }
    }
    cur.swap(next);
  }
  return true;
}

static bool blocked(int n, const Graph& a, const Path& p, const array<signed char, 12>& place) {
  unsigned in = 0;  // steps of p that are steps of D
  for (int i = 0; i + 1 < n; i++) {
    int d = abs(place[p.v[i]] - place[p.v[i + 1]]);
    if (d == 1 || d == n - 1) in |= 1u << i;
  }
  if (n - 1 - __builtin_popcount(in) < FAR || (p.cuts & ~in)) return false;
  vector<array<int, 2>> runs;
  int best = 0;
  for (int i = 0; i < n - 1; i++) if (in >> i & 1) {
    int j = i;
    while (in >> j & 1) j++;
    runs.push_back({i, j});
    best = max(best, j - i);
    i = j;
  }
  for (auto [i, j] : runs)
    if (j - i == best && !(p.cuts & ~(((1u << best) - 1) << i)) && stuck(n, a, p, i, j)) return true;
  return false;
}

static Result run(const Graph& a, bool everyGraph, bool count) {
  const int n = a.size();
  Result r;
  for (int i = 0; i < n; i++) for (int j = 0; j < i; j++)
    if (!(a[i] >> j & 1) && __builtin_popcount(a[i]) + __builtin_popcount(a[j]) < n) r.ore = false;
  if (r.ore && !everyGraph) { r.cross = false; return r; }
  vector<Path> P;
  vector<array<signed char, 12>> cycles;
  Path c;
  function<bool(int, unsigned)> go = [&](int k, unsigned used) {
    if (k == n) {
      if (c.v[0] < c.v[n - 1]) {
        c.cuts = crossings(n, a, c.v);
        if (!c.cuts) return false;
        r.least = min(r.least, __builtin_popcount(c.cuts));
        P.push_back(c);
      }
      if (c.v[0] == 0 && c.v[1] < c.v[n - 1] && (a[0] >> c.v[n - 1] & 1)) {
        array<signed char, 12> s{};
        for (int i = 0; i < n; i++) s[c.v[i]] = i;
        cycles.push_back(s);
      }
      return true;
    }
    for (unsigned m = (k ? a[c.v[k - 1]] : (1u << n) - 1) & ~used; m; m &= m - 1) {
      int w = __builtin_ctz(m);
      c.v[k] = w;
      if (!go(k + 1, used | 1u << w)) return false;
    }
    return true;
  };
  r.cross = go(0, 0) && !P.empty();
  if (!r.cross) return r;
  r.paths = P.size();
  r.cycles = cycles.size();
  for (auto& s : cycles) {
    bool ok = true;
    for (size_t q = 0; ok && q < P.size(); q++) if (blocked(n, a, P[q], s)) { ok = false; swap(P[q], P[q / 2]); }
    if (ok) { r.any = true; r.hubs++; } else r.all = false;
    if (!count && r.any && (ONE || !r.all)) break;
  }
  return r;
}

int main(int argc, char** argv) {
  if (argc < 2) return 1;
  MOVES = atoi(argv[1]);
  string mode;
  for (int i = 2; i < argc; i++) if (!strcmp(argv[i], "one")) ONE = true; else mode = argv[i];
  vector<Graph> G;
  if (mode == "pads") {
    Graph a(12, 0);
    for (int i = 0; i < 12; i++) for (int s : {3, 4, 5, 7, 8, 9}) a[i] |= 1u << (i + s) % 12;
    G.push_back(a);
  } else for (string s; getline(cin, s);) {
    const int n = s[0] - 63;
    if (n > 12) return 1;
    Graph a(n, 0);
    int b = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, b++)
      if ((s[1 + b / 6] - 63) >> (5 - b % 6) & 1) { a[i] |= 1u << j; a[j] |= 1u << i; }
    G.push_back(a);
  }
  long t[2][4] = {};
  atomic<size_t> next{0};
  mutex mu;
  vector<thread> th;
  for (int z = 0; z < 16; z++) th.emplace_back([&] {
    for (size_t i; (i = next++) < G.size();) {
      Result r = run(G[i], mode != "", mode == "pads");
      if (!r.cross) continue;
      lock_guard<mutex> g(mu);
      long* q = t[!r.ore];
      q[0]++; q[1] += r.any; q[2] += r.all; q[3] += r.least >= 2;
      if (mode == "pads") printf("%zu paths, %zu cycles, %zu of them hubs\n", r.paths, r.cycles, r.hubs);
    }
  });
  for (auto& x : th) x.join();
  for (int o = 0; o < 2; o++) {
    printf("%s: with the crossing property %ld, a hub %ld, ", o ? "Ore's condition fails" : "Ore's condition holds",
           t[o][0], t[o][1]);
    if (!ONE) printf("every cycle a hub %ld, ", t[o][2]);
    printf("two crossings on every path %ld\n", t[o][3]);
  }
}
