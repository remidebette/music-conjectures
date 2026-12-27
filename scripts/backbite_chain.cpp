// Which graphs with the crossing property are reached from an Ore graph by taking away one edge at a time,
// each graph on the way having the crossing property? (`CrossingProperty.backbiteLinked_of_shadows` and
// `CrossingProperty.backbiteLinked_of_sup_edge`, MusicConjectures/Paths/BackbiteOre.lean.)
//
// Reads graph6 lines, for example from nauty's `geng -c 8`. For each graph with the crossing property on
// which Ore's condition fails, it looks for edges to add one by one up to a graph with Ore's condition,
//   by degrees: the two vertices have degrees adding up to at least n;
//   by shadows: every Hamiltonian path through the new edge has a path of the graph with at most two steps
//               out of it, got by turning one stretch round (weaker than the degree condition).
// It prints the counts, then the graphs reached by neither ("left ...").
//
//   g++ -O3 -march=native -std=c++20 -pthread scripts/backbite_chain.cpp -o backbite_chain
//   geng -c 8 | ./backbite_chain
#include <atomic>
#include <functional>
#include <iostream>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using Graph = vector<unsigned>;  // neighbours as bits

static int deg(const Graph &g, int v) { return __builtin_popcount(g[v]); }
static bool adj(const Graph &g, int u, int v) { return g[u] >> v & 1; }

// Every Hamiltonian path has a crossing, and there is one.
static bool crossing(const Graph &g) {
  int n = g.size(), p[16];
  bool any = false;
  function<bool(int, unsigned)> go = [&](int k, unsigned used) {
    if (k == n) {
      any = true;
      for (int i = 0; i + 1 < n; i++)
        if (adj(g, p[0], p[i + 1]) && adj(g, p[n - 1], p[i])) return true;
      return false;
    }
    for (unsigned m = (k ? g[p[k - 1]] : (1u << n) - 1) & ~used; m; m &= m - 1) {
      p[k] = __builtin_ctz(m);
      if (!go(k + 1, used | 1u << p[k])) return false;
    }
    return true;
  };
  return go(0, 0) && any;
}

static bool ore(const Graph &g) {
  int n = g.size();
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      if (!adj(g, i, j) && deg(g, i) + deg(g, j) < n) return false;
  return true;
}

// Every Hamiltonian path of g + uv through uv has a shadow in g.
static bool shadows(const Graph &g, int u, int v) {
  int n = g.size(), p[16];
  if (deg(g, u) + deg(g, v) >= n) return true;
  // p[0..m) runs from u to one end, p[m..n) from v to the other
  function<bool(int, int, unsigned)> second = [&](int k, int m, unsigned used) {
    if (k == n) {
      if (adj(g, v, p[m - 1]) || adj(g, u, p[n - 1])) return true;
      for (int i = 0; i + 1 < m; i++)
        if (adj(g, v, p[i]) && adj(g, u, p[i + 1])) return true;
      for (int i = m; i + 1 < n; i++)
        if (adj(g, u, p[i]) && adj(g, v, p[i + 1])) return true;
      return false;
    }
    for (unsigned q = g[p[k - 1]] & ~used; q; q &= q - 1) {
      p[k] = __builtin_ctz(q);
      if (!second(k + 1, m, used | 1u << p[k])) return false;
    }
    return true;
  };
  function<bool(int, unsigned)> first = [&](int k, unsigned used) {
    p[k] = v;
    if (!second(k + 1, k, used)) return false;
    for (unsigned q = g[p[k - 1]] & ~used; q; q &= q - 1) {
      p[k] = __builtin_ctz(q);
      if (!first(k + 1, used | 1u << p[k])) return false;
    }
    return true;
  };
  p[0] = u;
  return first(1, 1u << u | 1u << v);
}

static bool reach(const Graph &g, bool byShadows, set<Graph> &bad) {
  if (ore(g)) return true;
  if (bad.count(g)) return false;
  int n = g.size();
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) {
      if (adj(g, i, j) || (!byShadows && deg(g, i) + deg(g, j) < n)) continue;
      Graph h = g;
      h[i] |= 1u << j;
      h[j] |= 1u << i;
      if (crossing(h) && (!byShadows || shadows(g, i, j)) && reach(h, byShadows, bad)) return true;
    }
  bad.insert(g);
  return false;
}

int main() {
  vector<string> lines;
  for (string s; getline(cin, s);) lines.push_back(s);
  atomic<size_t> next{0};
  mutex mu;
  long nOre = 0, nCross = 0, nDeg = 0, nShadow = 0;
  vector<string> left;
  vector<thread> pool;
  for (unsigned t = 0; t < max(1u, thread::hardware_concurrency()); t++)
    pool.emplace_back([&] {
      for (size_t i; (i = next++) < lines.size();) {
        const string &s = lines[i];
        int n = s[0] - 63, b = 0;
        Graph g(n, 0);
        for (int j = 1; j < n; j++)
          for (int k = 0; k < j; k++, b++)
            if ((s[1 + b / 6] - 63) >> (5 - b % 6) & 1) g[k] |= 1u << j, g[j] |= 1u << k;
        if (ore(g)) {
          lock_guard<mutex> l(mu);
          nOre++;
          continue;
        }
        if (!crossing(g)) continue;
        set<Graph> bad1, bad2;
        bool d = reach(g, false, bad1), e = d || reach(g, true, bad2);
        lock_guard<mutex> l(mu);
        nCross++, nDeg += d, nShadow += e;
        if (!e) left.push_back(s);
      }
    });
  for (auto &t : pool) t.join();
  cout << "Ore " << nOre << "; crossing, not Ore " << nCross << "; reached by degrees " << nDeg
       << "; reached by shadows " << nShadow << "\n";
  for (auto &s : left) cout << "left " << s << "\n";
}
