// Which orders of the blocks need a crossing for the step on the number of joints, and whether this rule is enough:
// ask for the crossing of P; if nothing is won, turn one end ring of P, or both, and ask for the crossing of that path.
// The first and last vertex of each block are set apart. A computation, not a Lean proof
// (notes/problems/arxiv-2610.05068.md, "One rule for the crossings").
//
//   g++ -O3 -std=c++20 -pthread scripts/backbite_turn.cpp -o backbite_turn
//   ./backbite_turn J lengths [list]
//
// J: joints of P. lengths: 0 for blocks of 3 vertices or more, 1 for every pattern of 1, 2, and 3 or more. Two paths are linked when they are at most J - 2 steps apart, or both at most J - 1 steps away from one loop.
// Won: a linked path with fewer joints, or with as many where the longest stretch A of P is longer. A is not at an end
// of P: that case is won by one backbite. Prints, with "list", every order that resists the crossing of P alone.
#define BLOCKS_NO_MAIN
#include "backbite_blocks.cpp"
#include <atomic>
#include <mutex>
#include <thread>

// A block of length 1 is one vertex, of length 2 two vertices; one of length 3 (3 or more) is cut in first
// vertex, middle, last vertex. home: the block each piece comes from.
static State ends(State s, const Items& length, Items& home) {
  int n = s.blocks;
  home.clear();
  for (int b = 0; b < n; b++) home.push_back(b);
  for (int b = 0; b < n; b++) {
    s.single[b] = 0;
    for (int i = 1; i < length[b]; i++) { s = split(s, i == 1 ? b : s.blocks - 1); home.push_back(b); }
    s.single[b] = s.single[length[b] == 1 ? b : s.blocks - 1] = 1;
  }
  return s;
}

static Edges stepsOf(const Graph& g, const Items& p) {
  Edges e = 0;
  for (size_t i = 0; i + 1 < p.size(); i++) e |= 1ull << g.find(p[i] ^ 1, p[i + 1]);
  return e;
}

// Is the path of the state linked to a better one?
static bool wins(const State& s) {
  Graph g(s);
  if (g.id.size() > 63) throw runtime_error("too many edges");
  vector<Path> all = allPaths(s, g);
  vector<Edges> loops;
  for (auto& q : all) {
    auto it = g.id.find(g.key(q.items[0], q.items.back() ^ 1));
    if (it != g.id.end() && !(q.edges >> it->second & 1)) loops.push_back(q.edges | 1ull << it->second);
  }
  sort(loops.begin(), loops.end());
  loops.erase(unique(loops.begin(), loops.end()), loops.end());
  vector<char> seen(all.size()), used(loops.size());
  Edges first = stepsOf(g, s.path);
  vector<Edges> queue{first};
  for (size_t h = 0; h < queue.size(); h++) {
    Edges x = queue[h];
    bool won = false;
    auto add = [&](size_t i) {
      seen[i] = 1;
      queue.push_back(all[i].edges);
      won |= better(s, g, all[i]);
    };
    auto far = [](Edges a, Edges b) { return __builtin_popcountll(a & ~b); };
    for (size_t i = 0; i < all.size(); i++)
      if (!seen[i] && far(x, all[i].edges) <= J - 2) add(i);
    for (size_t z = 0; z < loops.size(); z++) {
      if (used[z] || far(x, loops[z]) > J - 1) continue;
      used[z] = 1;
      for (size_t i = 0; i < all.size(); i++)
        if (!seen[i] && far(all[i].edges, loops[z]) <= J - 1) add(i);
    }
    if (won) return true;
  }
  return false;
}

// After a crossing of P: the least number of end rings to turn so that the crossing of the new path wins; 3 if none.
static int turns(const State& s) {
  Graph g(s);
  Edges p = stepsOf(g, s.path);
  vector<Path> all = allPaths(s, g);
  for (int d = 1; d <= 2; d++)
    for (auto& q : all) {
      if (__builtin_popcountll(p & ~q.edges) != d) continue;
      bool known = true;    // only edges of the loop and of P
      for (Edges e = q.edges & ~p; e; e &= e - 1) known &= g.loop[__builtin_ctzll(e)];
      if (!known) continue;
      bool ok = true;
      for (auto& y : crossings(s, q.items)) if (!wins(y)) { ok = false; break; }
      if (ok) return d;
    }
  return 3;
}

int main(int argc, char** argv) {
  if (argc < 3) { cerr << "J lengths [list]\n"; return 1; }
  J = atoi(argv[1]);
  bool allLengths = atoi(argv[2]), list = argc > 3;
  if (J < 4) return 1;
  maxJump = J - 2;
  maxSteps = 20000000;
  maxPaths = 200000;
  int n = J + 1;
  long arrangements = 1;
  for (int i = 1; i <= J; i++) arrangements *= i;
  atomic<long> next{0};
  mutex lock;
  long orders = 0, resist = 0, cuts = 0, turned[4] = {};
  int patterns = 1;
  for (int i = 0; i < n; i++) patterns *= 3;
  vector<thread> threads;
  for (unsigned t = 0; t < thread::hardware_concurrency(); t++)
    threads.emplace_back([&] {
      for (long a; (a = next++) < arrangements;) {
        Items p, rest;
        for (int i = 1; i <= J; i++) rest.push_back(i);
        long r = a;
        for (int i = J; i > 0; i--) { p.push_back(rest[r % i]); r /= i; rest.erase(find(rest.begin(), rest.end(), p.back())); }
        for (int signs = 0; signs < 1 << J; signs++) {
          Items order{0};
          for (int i = 0; i < J; i++) order.push_back(2 * p[i] + (signs >> i & 1));
          State plain = start(order, true, 0);
                    if (reach(plain).win) continue;
          string name;
          for (int x : order) name += string(x & 1 ? " -" : " +") + to_string(x / 2);
          bool some = false;
          for (int code = allLengths ? 0 : patterns - 1; code < patterns; code++) {
            Items length, home;
            for (int b = 0, c = code; b < n; b++, c /= 3) length.push_back(c % 3 + 1);
            if (wins(ends(plain, length, home))) continue;
            some = true;
            { lock_guard<mutex> l(lock); resist++; }
            int longest = *max_element(length.begin(), length.end());
            if (longest < 3 && max(length[0], length[J]) == longest) continue;    // A at an end of P
            for (int k = 1; k < J; k++) {
              if (length[k] != longest) continue;
              State s = plain;
              s.longest = {2 * k};
              s = ends(s, length, home);
              auto after = crossings(s, s.path);
              for (size_t j = 0; j < after.size(); j++) {
                int d = wins(after[j]) ? 0 : turns(after[j]);
                lock_guard<mutex> l(lock);
                cuts++;
                turned[d]++;
                if (d == 0 || (!list && d < 3)) continue;
                size_t steps = s.path.size() - 1;
                string where;
                if (j < steps) {
                  int u = home[s.path[j] / 2], v = home[s.path[j + 1] / 2];
                  where = u != v ? "at the joint after " + to_string(u) : "at an end vertex of " + to_string(u);
                } else {
                  size_t c = j - steps, i = 0;
                  while (s.single[s.path[i] / 2] || c--) i++;
                  where = "in the middle of " + to_string(home[s.path[i] / 2]);
                }
                string size;
                for (int x : length) size += to_string(x);
                printf("loop%s, lengths %s, A = %d, cut %s: %s\n", name.c_str(), size.c_str(), k, where.c_str(), d == 3 ? "not won" : d == 1 ? "one ring turned" : "two rings turned");
              }
            }
          }
          lock_guard<mutex> l(lock);
          orders += some;
        }
      }
    });
  for (auto& t : threads) t.join();
  printf("%d joints, %s: %ld orders resist without a crossing (%ld with lengths); %ld crossings of P, %ld resist; won by turning one ring %ld, two %ld, not won %ld\n",
         J, allLengths ? "all lengths" : "long blocks", orders, resist, cuts, cuts - turned[0], turned[1], turned[2], turned[3]);
}
