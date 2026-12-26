// "Remove one stretch": for each order of the blocks that is won without a crossing, is there a block that can be
// taken out so that a solution of the smaller order lifts back? A computation, not a Lean proof
// (notes/problems/arxiv-2610.05068.md, "Removing one stretch").
//
//   g++ -O3 -std=c++20 -pthread scripts/backbite_remove.cpp -o backbite_remove
//   ./backbite_remove J together
//
// J: joints of P. together: 1 to look also for the largest set of blocks that can go at once (blocks kept whole).
//
// Without block i, P has a new joint c and the loop a new edge g. A path of the smaller order lifts when it uses exactly
// one of c and g; lifted, it goes straight through i: in and out by joints of P, or in and out by edges of the loop. So
// the test is made on the lifted paths: is there a win where every path and loop goes straight through i? This asks a
// little less than to solve the smaller order by its own rules (backbite_remove.py does that). When c and g are the
// same edge, the block does not count. Blocks are kept whole first; if no block can go, the end vertices of the others
// are set apart (blocks of 3 vertices or more). Orders where a joint of P is an edge of the loop are left out.
#define BLOCKS_NO_MAIN
#include "backbite_blocks.cpp"
#include <atomic>
#include <mutex>
#include <thread>
typedef unsigned Set;    // a set of blocks

struct Item { Edges edges; int joints; Set straight; };
struct System { Edges first = 0; vector<Item> paths, loops; };

// The end vertices of every block but one are set apart.
static State endsBut(State s, int keep) {
  int n = s.blocks;
  for (int b = 0; b < n; b++) {
    if (b == keep) continue;
    s = split(s, b);
    s = split(s, s.blocks - 1);
    s.single[b] = s.single[s.blocks - 1] = 1;
  }
  return s;
}

// All paths and loops of a state, with the blocks of `whole` that they pass straight.
static System listAll(const State& s, Set whole) {
  System r;
  Graph g(s);
  auto isLoop = [&](int a, int b) { return (int)g.loop[g.find(a, b)]; };
  auto in = [&](int b) { return b <= J && (whole >> b & 1); };
  for (size_t i = 0; i + 1 < s.path.size(); i++) r.first |= 1ull << g.find(s.path[i] ^ 1, s.path[i + 1]);
  for (auto& q : allPaths(s, g)) {
    const Items& p = q.items;
    int m = p.size();
    Set straight = 0;
    for (int i = 1; i + 1 < m; i++)
      if (in(p[i] / 2) && isLoop(p[i - 1] ^ 1, p[i]) == isLoop(p[i] ^ 1, p[i + 1])) straight |= 1u << p[i] / 2;
    r.paths.push_back({q.edges, q.joints, straight});
    auto it = g.id.find(g.key(p[0], p[m - 1] ^ 1));
    if (it == g.id.end() || (q.edges >> it->second & 1)) continue;
    int closing = g.loop[it->second];
    if (in(p[0] / 2) && isLoop(p[0] ^ 1, p[1]) == closing) straight |= 1u << p[0] / 2;
    if (in(p[m - 1] / 2) && isLoop(p[m - 2] ^ 1, p[m - 1]) == closing) straight |= 1u << p[m - 1] / 2;
    r.loops.push_back({q.edges | 1ull << it->second, 0, straight});
  }
  return r;
}

// Is P linked to a path with fewer joints, by paths and loops that all go straight through the blocks of `need`?
static bool wins(const System& S, Set need) {
  auto far = [](Edges a, Edges b) { return __builtin_popcountll(a & ~b); };
  auto ok = [&](const Item& x) { return (x.straight & need) == need; };
  vector<char> seen(S.paths.size()), used(S.loops.size());
  vector<Edges> queue{S.first};
  for (size_t h = 0; h < queue.size(); h++) {
    Edges x = queue[h];
    for (size_t i = 0; i < S.paths.size(); i++) {
      auto& p = S.paths[i];
      if (seen[i] || !ok(p) || far(x, p.edges) > J - 2) continue;
      if (p.joints < J) return true;
      seen[i] = 1;
      queue.push_back(p.edges);
    }
    for (size_t z = 0; z < S.loops.size(); z++) {
      auto& c = S.loops[z];
      if (used[z] || !ok(c) || far(x, c.edges) > J - 1) continue;
      used[z] = 1;
      for (size_t i = 0; i < S.paths.size(); i++) {
        auto& p = S.paths[i];
        if (seen[i] || !ok(p) || far(p.edges, c.edges) > J - 1) continue;
        if (p.joints < J) return true;
        seen[i] = 1;
        queue.push_back(p.edges);
      }
    }
  }
  return false;
}

// Do the edge from u to v and the joint from block a to block b (a before b on P) have the same ends?
static bool same(int u, int v, int a, int b) {
  int x = 2 * a + 1, y = 2 * b;
  return (u == x && v == y) || (u == y && v == x);
}

int main(int argc, char** argv) {
  if (argc < 3) { cerr << "J together\n"; return 1; }
  J = atoi(argv[1]);
  bool together = atoi(argv[2]);
  if (J < 4) return 1;
  maxSteps = 20000000;
  maxPaths = 200000;
  long arrangements = 1;
  for (int i = 1; i <= J; i++) arrangements *= i;
  atomic<long> next{0}, orders{0}, resist{0}, whole{0}, apart{0}, none{0};
  map<int, long> turning;
  mutex lock;
  vector<thread> threads;
  for (unsigned t = 0; t < thread::hardware_concurrency(); t++)
    threads.emplace_back([&] {
      map<int, long> mine;
      for (long a; (a = next++) < arrangements;) {
        Items p, rest;
        for (int i = 1; i <= J; i++) rest.push_back(i);
        long r = a;
        for (int i = J; i > 0; i--) { p.push_back(rest[r % i]); r /= i; rest.erase(find(rest.begin(), rest.end(), p.back())); }
        for (int signs = 0; signs < 1 << J; signs++) {
          Items order{0};
          for (int i = 0; i < J; i++) order.push_back(2 * p[i] + (signs >> i & 1));
          bool joined = false;
          Set inner = 0;    // the blocks that may go
          for (int q = 0; q <= J; q++) {
            int before = order[(q + J) % (J + 1)] ^ 1, after = order[(q + 1) % (J + 1)], b = order[q] / 2;
            for (int i = 0; i < J; i++) joined |= same(order[q] ^ 1, after, i, i + 1);
            if (b > 0 && b < J && !same(before, after, b - 1, b + 1)) inner |= 1u << b;
          }
          if (joined) continue;
          orders++;
          State s = start(order, true, 0);
          System S = listAll(s, ~0u);
          bool won = wins(S, 0);
          Set can = 0;
          if (won) for (int i = 1; i < J; i++) if (wins(S, 1u << i)) can |= 1u << i;
          if (won && together) {
            int most = 0;
            for (Set T = 2; T < 1u << J; T += 2)
              if (__builtin_popcount(T) > most && !(T & ~can) && wins(S, T)) most = __builtin_popcount(T);
            mine[J + 1 - most]++;
          }
          if (can & inner) { whole++; continue; }
          if (!won && !wins(listAll(endsBut(s, -1), 0), 0)) { resist++; continue; }
          for (int i = 1; i < J && !(can & inner); i++)
            if ((inner >> i & 1) && wins(listAll(endsBut(s, i), 1u << i), 1u << i)) can |= 1u << i;
          if (can & inner) { apart++; continue; }
          none++;
          string name;
          for (int x : order) name += string(x & 1 ? " -" : " +") + to_string(x / 2);
          lock_guard<mutex> l(lock);
          printf("no block can go:%s\n", name.c_str());
        }
      }
      lock_guard<mutex> l(lock);
      for (auto& x : mine) turning[x.first] += x.second;
    });
  for (auto& t : threads) t.join();
  printf("%d joints: %ld orders, %ld resist without a crossing; a block can go in %ld with whole blocks, in %ld more with ends set apart; no block can go in %ld\n",
         J, (long)orders, (long)resist, (long)whole, (long)apart, (long)none);
  if (together) {
    printf("blocks that stay when as many as possible go at once, and number of orders:");
    for (auto& x : turning) printf(" %d: %ld;", x.first, x.second);
    printf("\n");
  }
}
