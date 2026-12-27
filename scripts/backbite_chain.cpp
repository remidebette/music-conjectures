// Adding edges to a graph with the crossing property, one at a time, without losing the property.
// By `CrossingProperty.backbiteLinked_of_edge` (MusicConjectures/Paths/BackbiteOre.lean), if backbites link
// all Hamiltonian paths of the last graph, they link those of the first.
//
// Reads graph6 lines, for example from nauty's `geng -c 8`. It prints
//   how many graphs have the crossing property and not Ore's condition;
//   how many of them lead to a graph with Ore's condition ("reached");
//   how many are *full*: not complete, and every edge added loses the property (`CrossingFull`);
//   then the full graphs, with their degrees.
//
//   g++ -O3 -march=native -std=c++20 -pthread scripts/backbite_chain.cpp -o backbite_chain
//   geng -c 8 | ./backbite_chain
#include <algorithm>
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

// Can edges be added, keeping the crossing property, up to a graph with Ore's condition?
// `full` is set when no edge at all can be added to g.
static bool reach(const Graph &g, set<Graph> &bad, bool *full = nullptr) {
  if (ore(g)) return true;
  if (bad.count(g)) return false;
  int n = g.size();
  if (full) *full = true;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) {
      if (adj(g, i, j)) continue;
      Graph h = g;
      h[i] |= 1u << j;
      h[j] |= 1u << i;
      if (!crossing(h)) continue;
      if (full) *full = false;
      if (reach(h, bad)) return true;
    }
  bad.insert(g);
  return false;
}

int main() {
  vector<string> lines;
  for (string s; getline(cin, s);) lines.push_back(s);
  atomic<size_t> next{0};
  mutex mu;
  long nOre = 0, nCross = 0, nReached = 0;
  vector<string> fulls;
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
        set<Graph> bad;
        bool full = false, r = reach(g, bad, &full);
        string line = s + "  degrees";
        vector<int> d;
        for (int v = 0; v < n; v++) d.push_back(deg(g, v));
        sort(d.begin(), d.end());
        for (int x : d) line += " " + to_string(x);
        lock_guard<mutex> l(mu);
        nCross++, nReached += r;
        if (full) fulls.push_back(line);
      }
    });
  for (auto &t : pool) t.join();
  sort(fulls.begin(), fulls.end());
  cout << "Ore " << nOre << "; crossing, not Ore " << nCross << "; reached " << nReached << "; full "
       << fulls.size() << "\n";
  for (auto &s : fulls) cout << s << "\n";
}
