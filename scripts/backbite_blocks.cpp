// Certificates for the step on the number of joints, for blocks of any length, written as a Lean file
// for the checker of MusicConjectures/Paths/BackbiteBlocks.lean and BackbiteOrders.lean.
//
//   g++ -O3 -std=c++20 -pthread scripts/backbite_blocks.cpp -o backbite_blocks
//   ./backbite_blocks J longest tries parts > MusicConjectures/Paths/BackbiteJointsFour.lean  (and so on;
//   3 1 200 0 for BackbiteJointsThree.lean)
//
// J: the number of joints of the path, which has J + 1 blocks. longest: 1 to use the longest stretch.
// parts: 1 to cut the table in 2 J lists, each with its own check.
//
// Block s has the sides 2s and 2s+1; an item of a path is the side where a block is entered. The loop meets
// the blocks in some order; the tree of orders is walked, and a branch stops as soon as the edges of the
// loop met so far are enough for a certificate (or for one certificate for each longest block).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <future>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> Items;
typedef uint64_t Edges;  // a set of edges, numbered by Graph

static int J;             // joints of the path
static int maxJump;       // J - 2: steps that a jump may change
static bool useLongest;
static int tries;
static long maxSteps = 200000;    // limits of the list of paths of one state
static size_t maxPaths = 3000;

struct Edge { int a, b; bool loop; };

struct State {
  int blocks = 0;
  vector<Edge> edges;
  vector<char> single;    // the block has one vertex
  Items path, longest;
};

static int side(const State& s, int a) { return s.single[a / 2] ? a / 2 * 2 : a; }

// Block s is cut in two; its last side goes to the new block.
static void cutItems(Items& p, int s, int fresh) {
  Items r;
  for (int i : p)
    if (i == 2 * s) { r.push_back(i); r.push_back(2 * fresh); }
    else if (i == 2 * s + 1) { r.push_back(2 * fresh + 1); r.push_back(i); }
    else r.push_back(i);
  p = r;
}

static State split(State s, int b) {
  int fresh = s.blocks++;
  s.single.push_back(0);
  for (auto& e : s.edges) {
    if (e.a == 2 * b + 1) e.a = 2 * fresh + 1;
    if (e.b == 2 * b + 1) e.b = 2 * fresh + 1;
  }
  s.edges.push_back({2 * b + 1, 2 * fresh, true});
  cutItems(s.path, b, fresh);
  cutItems(s.longest, b, fresh);
  return s;
}

// The edges of a state, numbered, sides of a block of one vertex being the same.
struct Graph {
  const State& s;
  map<pair<int, int>, int> id;
  vector<char> loop;
  vector<vector<pair<int, int>>> next;
  explicit Graph(const State& s) : s(s), next(2 * s.blocks) {
    for (auto& e : s.edges) {
      auto k = key(e.a, e.b);
      auto [it, fresh] = id.insert({k, (int)id.size()});
      if (fresh) {
        loop.push_back(e.loop);
        next[k.first].push_back({k.second, it->second});
        if (k.first != k.second) next[k.second].push_back({k.first, it->second});
      } else if (e.loop) loop[it->second] = 1;
    }
  }
  pair<int, int> key(int a, int b) const {
    a = side(s, a); b = side(s, b);
    return a < b ? make_pair(a, b) : make_pair(b, a);
  }
  int find(int a, int b) const { return id.at(key(a, b)); }
};

struct Path { Items items; Edges edges; int joints; };

struct Reach {            // the paths linked to the path of the state by jumps
  bool win = false;
  vector<Items> chain;    // when it wins, the jumps
  vector<Path> found;     // when it does not, all the paths found
};

static vector<Path> allPaths(const State& s, const Graph& g) {
  vector<Path> r;
  Items p;
  uint64_t used = 0;
  long steps = 0;
  function<void(int, Edges, int)> go = [&](int a, Edges e, int joints) {
    if (++steps > maxSteps || r.size() >= maxPaths) return;
    int b = a / 2, out = s.single[b] ? 2 * b : a ^ 1;
    used |= 1ull << b;
    p.push_back(a);
    if ((int)p.size() == s.blocks) {
      if (p[0] <= (p.back() ^ 1)) r.push_back({p, e, joints});
    } else
      for (auto [c, i] : g.next[out])
        if (!(used >> (c / 2) & 1) && !(e >> i & 1)) go(c, e | 1ull << i, joints + !g.loop[i]);
    p.pop_back();
    used &= ~(1ull << b);
  };
  for (int b = 0; b < s.blocks; b++)
    for (int d = 0; d < (s.single[b] ? 1 : 2); d++) go(2 * b + d, 0, 0);
  return r;
}

// Fewer joints, or as many and a longer longest stretch.
static bool better(const State& s, const Graph& g, const Path& q) {
  if (q.joints != J || s.longest.empty()) return q.joints < J;
  for (int back = 0; back < 2; back++) {
    Items f = q.items;
    if (back) { reverse(f.begin(), f.end()); for (int& i : f) i ^= 1; }
    size_t n = s.longest.size();
    for (size_t i = 0; i + n <= f.size(); i++) {
      bool same = true;
      for (size_t j = 0; j < n; j++) same &= side(s, f[i + j]) == side(s, s.longest[j]);
      auto isLoop = [&](size_t a) { return g.loop[g.find(f[a] ^ 1, f[a + 1])]; };
      if (same && ((i && isLoop(i - 1)) || (i + n < f.size() && isLoop(i + n - 1)))) return true;
    }
  }
  return false;
}

static Reach reach(const State& s) {
  Reach r;
  Graph g(s);
  if (g.id.size() > 63) return r;
  Path start{s.path, 0, 0};
  for (size_t i = 0; i + 1 < s.path.size(); i++) {
    int e = g.find(s.path[i] ^ 1, s.path[i + 1]);
    start.edges |= 1ull << e;
    start.joints += !g.loop[e];
  }
  if (better(s, g, start)) { r.win = true; return r; }
  vector<Path> all = allPaths(s, g), queue{start};
  vector<int> from{-1};
  set<Edges> seen{start.edges};
  for (size_t h = 0; h < queue.size(); h++) {
    Edges x = queue[h].edges;
    for (auto& q : all) {
      if (__builtin_popcountll(x & ~q.edges) > maxJump || !seen.insert(q.edges).second) continue;
      queue.push_back(q);
      from.push_back(h);
      if (better(s, g, q)) {
        r.win = true;
        for (int i = queue.size() - 1; i > 0; i = from[i]) r.chain.push_back(queue[i].items);
        reverse(r.chain.begin(), r.chain.end());
        return r;
      }
    }
  }
  r.found = queue;
  return r;
}

// Certificates, as in the inductive type Cert of the Lean file.
struct Cert {
  char kind = 'd';        // d: jumps, x: crossing, r / l: last / first vertex of a block set apart
  int block = 0;
  Items path;
  vector<Items> chain;
  vector<Cert> parts;
};

static long size(const Cert& c) {
  long n = 1 + c.chain.size();
  for (auto& p : c.parts) n += size(p);
  return n;
}

static vector<State> crossings(const State& s, const Items& f) {
  vector<State> r;
  auto cut = [&](State x, const Items& p, int i) {
    x.edges.push_back({p[0], p[i + 1], false});
    x.edges.push_back({p.back() ^ 1, p[i] ^ 1, false});
    r.push_back(x);
  };
  int n = f.size();
  for (int i = 0; i + 1 < n; i++) cut(s, f, i);
  for (int i = 0; i < n; i++) {
    if (s.single[f[i] / 2]) continue;
    Items p = f;
    cutItems(p, f[i] / 2, s.blocks);
    cut(split(s, f[i] / 2), p, i);
  }
  return r;
}

static vector<State> peel(const State& s, int b, bool last) {
  State one = s, more = split(s, b);
  one.single[b] = 1;
  more.single[last ? s.blocks : b] = 1;
  return {one, more};
}

struct Search { long nodes = 0; double noise = 0; mt19937 random; };

static bool solve(const State& s, Cert& out, Search& S, int depth) {
  Reach a = reach(s);
  if (a.win) { out = Cert(); out.chain = a.chain; return true; }
  if (depth == 0 || S.nodes++ > 60 || s.blocks > 26) return false;
  struct Move { Cert c; double cost; };
  vector<Move> moves;
  auto cost = [&](const vector<State>& next, double base) {
    for (auto& x : next) { Reach z = reach(x); if (!z.win) base += 1 + 0.05 * z.found.size(); }
    return base + S.noise * (S.random() % 1000) / 1000;
  };
  for (int b = 0; b < s.blocks; b++)
    if (!s.single[b])
      for (int last = 0; last < 2; last++) {
        int here = 2 * b + last, degree = 0;
        for (auto& e : s.edges) degree += (e.a == here) + (e.b == here);
        bool end = s.path[0] == here || (s.path.back() ^ 1) == here;
        if (degree < 2 && !end && S.random() % 4) continue;
        Cert c;
        c.kind = last ? 'r' : 'l';
        c.block = b;
        moves.push_back({c, cost(peel(s, b, last), 0.3)});
      }
  for (size_t i = 0; i < a.found.size() && i < 12; i++) {
    Cert c;
    c.kind = 'x';
    c.path = a.found[i].items;
    moves.push_back({c, cost(crossings(s, c.path), 0.5)});
  }
  stable_sort(moves.begin(), moves.end(), [](auto& x, auto& y) { return x.cost < y.cost; });
  for (size_t i = 0; i < moves.size() && i < 2; i++) {
    Cert c = moves[i].c;
    bool ok = true;
    for (auto& x : c.kind == 'x' ? crossings(s, c.path) : peel(s, c.block, c.kind == 'r')) {
      Cert part;
      if (!solve(x, part, S, depth - 1)) { ok = false; break; }
      c.parts.push_back(part);
    }
    if (ok) { out = c; return true; }
    if (S.nodes > 60) return false;
  }
  return false;
}

// The smallest certificate found in some tries.
static bool best(const State& s, Cert& out, int rounds) {
  long small = -1;
  for (int t = 0; t < rounds; t++) {
    Search S;
    S.random.seed(t + 1);
    S.noise = t ? 0.3 * (t % 7) : 0;
    Cert c;
    if (!solve(s, c, S, 9)) continue;
    if (small < 0 || size(c) < small) { small = size(c); out = c; }
    if (t > 6 || small < 12) break;
  }
  return small >= 0;
}

// Trees of certificates, as in the inductive type Tree of the Lean file.
struct Tree { vector<Cert> leaf; vector<Tree> node; bool open = false; };

static long size(const Tree& t) {
  long n = 1;
  for (auto& c : t.leaf) n += size(c);
  for (auto& x : t.node) n += size(x);
  return n;
}

static State start(const Items& order, bool closed, int k) {
  State s;
  s.blocks = J + 1;
  s.single.assign(J + 1, 0);
  for (int i = 0; i <= J; i++) s.path.push_back(2 * i);
  for (int i = 0; i < J; i++) s.edges.push_back({2 * i + 1, 2 * i + 2, false});
  for (size_t i = 0; i + 1 < order.size(); i++) s.edges.push_back({order[i] ^ 1, order[i + 1], true});
  if (closed) s.edges.push_back({order.back() ^ 1, order[0], true});
  if (useLongest) s.longest = {2 * k};
  return s;
}

static bool leaf(const Items& order, bool closed, Tree& t, int rounds) {
  t = Tree();
  for (int k = 0; k < (useLongest ? J + 1 : 1); k++) {
    Cert c;
    if (!best(start(order, closed, k), c, rounds)) return false;
    t.leaf.push_back(c);
  }
  return true;
}

static Tree build(const Items& order, const Items& left) {
  Tree t;
  if (left.empty()) {
    if (!leaf(order, true, t, tries)) {
      t.open = true;
      string s = "open:";
      for (int a : order) s += " " + to_string(a);
      cerr << s + "\n";
    }
    return t;
  }
  bool early = leaf(order, false, t, 3);
  if (early && size(t) <= 2 + (useLongest ? J + 1 : 1)) return t;
  Tree n;
  vector<future<Tree>> parts;
  for (int b : left)
    for (int d = 0; d < 2; d++) {
      Items o = order, l;
      o.push_back(2 * b + d);
      for (int c : left) if (c != b) l.push_back(c);
      parts.push_back(async(order.size() < 3 ? launch::async : launch::deferred, build, o, l));
    }
  for (auto& p : parts) { n.node.push_back(p.get()); n.open |= n.node.back().open; }
  return early && (n.open || size(t) <= size(n)) ? t : n;
}

// The symbols read by Blocks.readTree.
static vector<int> symbols;
static void put(const Items& p) { symbols.insert(symbols.end(), p.begin(), p.end()); }
static void write(const Cert& c) {
  if (c.kind == 'd') {
    for (auto& p : c.chain) { put(p); symbols.push_back(55); }
    symbols.push_back(56);
    return;
  }
  for (auto& p : c.parts) write(p);
  if (c.parts.size() >= 55 || c.block >= 27) throw runtime_error("too large for one symbol");
  symbols.push_back(c.kind == 'x' ? c.parts.size() : c.block);
  put(c.path);
  symbols.push_back(c.kind == 'x' ? 57 : c.kind == 'r' ? 58 : 59);
}
static void write(const Tree& t) {
  for (auto& c : t.leaf) write(c);
  for (auto& x : t.node) write(x);
  symbols.push_back(t.node.empty() ? t.leaf.size() : t.node.size());
  symbols.push_back(t.node.empty() ? 60 : 61);
}

// The symbols as a Lean list: 40 symbols of 6 bits in one number, the first one lowest.
static void printList(const string& name, const string& doc) {
  printf("/-- %s -/\ndef %s : List ℕ := [\n", doc.c_str(), name.c_str());
  for (size_t i = 0; i < symbols.size(); i += 40) {
    string bits, hex;
    for (size_t j = i; j < min(i + 40, symbols.size()); j++)
      for (int b = 0; b < 6; b++) bits += '0' + ((symbols[j] + 1) >> b & 1);
    while (bits.size() % 4) bits += '0';
    for (size_t k = 0; k < bits.size(); k += 4) {
      int v = 0;
      for (int b = 0; b < 4; b++) v |= (bits[k + b] - '0') << b;
      hex += "0123456789abcdef"[v];
    }
    reverse(hex.begin(), hex.end());
    printf("%s  0x%s", i ? ",\n" : "", hex.c_str());
  }
  printf("]\n\n");
  symbols.clear();
}

#ifndef BLOCKS_NO_MAIN
int main(int argc, char** argv) {
  if (argc < 5) { cerr << "J longest tries parts\n"; return 1; }
  J = atoi(argv[1]); maxJump = J - 2; useLongest = atoi(argv[2]); tries = atoi(argv[3]);
  bool parts = atoi(argv[4]);
  string word = vector<string>{"three", "four", "five", "six", "seven", "eight"}.at(J - 3), name = word;
  name[0] = toupper(name[0]);
  const char* flag = useLongest ? "true" : "false";
  Items left;
  for (int b = 1; b <= J; b++) left.push_back(b);
  Tree t = build({0}, left);
  if (t.open) { cerr << "some orders are left open\n"; return 1; }
  function<long(const Tree&)> leaves = [&](const Tree& x) {
    long n = x.node.empty();
    for (auto& y : x.node) n += leaves(y);
    return n;
  };
  cerr << leaves(t) << " leaves\n";
  printf("module\n\npublic import MusicConjectures.Paths.BackbiteOrders\n\n/-!\n# Certificates for paths with %s joints\n\n", word.c_str());
  printf("The tree of certificates for the paths with %d joints, in the encoding of `Blocks.readTree`, and its\ncheck by the kernel. ", J);
  if (parts) printf("There is one list for each block and direction that the loop may meet first. ");
  printf("Written by\n`scripts/backbite_blocks.cpp` (`backbite_blocks %s %s %s %s`). Used in `BackbiteJoints.lean`.\n-/\n\n", argv[1], argv[2], argv[3], argv[4]);
  printf("@[expose] public section\n\nnamespace Backbite.Blocks\n\n");
  if (!parts) {
    write(t);
    printList("tree" + name, "The certificates for " + word + " joints.");
    printf("theorem checkTree_%s : checkTree %s %d %d ((List.range %d).map (· + 1)) 0 0 []\n    (readTree tree%s) = true := by decide +kernel\n\n", word.c_str(), flag, J, J + 1, J, name.c_str());
  } else {
    string all, facts;
    for (int k = 0; k < 2 * J; k++) {
      string a = to_string(k + 2), rest;
      for (int b : left) if (b != (k + 2) / 2) rest += (rest.empty() ? "" : ", ") + to_string(b);
      write(t.node[k]);
      printList("tree" + name + a, "The certificates for " + word + " joints, when the loop goes on from the first block to side " + a + ".");
      printf("theorem checkTree_%s_%s : checkTree %s %d %d [%s] 0 %s [(1, %s, true)]\n    (readTree tree%s%s) = true := by decide +kernel\n\n", word.c_str(), a.c_str(), flag, J, J + 1, rest.c_str(), a.c_str(), a.c_str(), name.c_str(), a.c_str());
      all += (k ? (k % 4 ? ", " : ",\n  ") : "") + ("readTree tree" + name + a);
      facts += (k ? (k % 4 ? ", " : ",\n    ") : "") + ("checkTree_" + word + "_" + a);
    }
    printf("/-- The certificates for %s joints. -/\ndef tree%s : Tree := .node [\n  %s]\n\n", word.c_str(), name.c_str(), all.c_str());
    printf("theorem checkTree_%s : checkTree %s %d %d ((List.range %d).map (· + 1)) 0 0 [] tree%s = true := by\n  simp [tree%s, checkTree, checkTrees, List.range_succ, opp,\n    %s]\n\n", word.c_str(), flag, J, J + 1, J, name.c_str(), name.c_str(), facts.c_str());
  }
  printf("end Backbite.Blocks\n");
}
#endif
