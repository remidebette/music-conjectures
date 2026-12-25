// The worlds, their questions and the moves, shared by backbite_prove.cpp and backbite_check.cpp
// (notes/problems/arxiv-2610.05068.md).
//
// Setting: P is a Hamiltonian path of a graph G, D a Hamiltonian cycle of G, A a maximal common
// stretch of P and D. Every path linked to P by backbites has a crossing. A WORLD lists some
// vertices 0..m-1 in the order of P. Between i and i+1: kind 0, consecutive in P; kind 1, a piece of
// P of any length >= 1; kind 2, such a piece all in D. Flags on pairs: 1 edge of G, 2 edge of D, 4 not
// in D. A goes from vertex l to vertex r. A world is CLOSED when, for every P, D, A it describes, P is
// linked to a path that contains A and has fewer steps out of D, or contains A and an edge of D
// leaving an end of A. It is enough to reach a path that contains A and whose two ends are joined
// (`Backbite.IsLoop.grow_of_endsJoined` in MusicConjectures/Paths/BackbiteGrow.lean). P has the fewest
// steps out of D among the paths linked to it that contain A. By the theorem every crossing of such a
// path cuts A. Fix an end of A; P and its first crossing are chosen so that the part of A from this end to
// the cut is as short as possible; a path as good as P with a shorter part also closes the world.
//
// A line "world question" says that the world is closed because all the cases of the question are:
//   next u       the next neighbour of u in D;
//   gap i L|R    the first step out of D in the gap i, from its left or right end, if there is one;
//   step i L|R   the first step in the gap i, from its left or right end: the gap is empty or not;
//   edge i       the step i,i+1 is in D or not;
//   cross q...   the place where the path q (linked to P by known moves) has its crossing.
// Each case must be closed by moves alone, or be a world of an earlier line.
#pragma once
#include <algorithm>
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

struct World {
  int m = 0, l = 0, r = 0;
  int side = 0, cut = 0;         // the crossing of P chosen first cuts A next to the vertex cut; the part
                                 // of A from l (side 0) or r (side 1) to cut is as short as possible
  vector<int> kind;              // m-1 entries
  vector<vector<int>> flag;      // symmetric, bits 1, 2, 4
  void set(int a, int b, int f) { flag[a][b] |= f; flag[b][a] |= f; }
};

inline World decode(const string& h) {
  vector<int> v;
  for (size_t i = 0; i + 1 < h.size(); i += 2) v.push_back(stoi(h.substr(i, 2), nullptr, 16));
  World w; w.m = v.at(0); w.l = v.at(1); w.r = v.at(2); w.side = v.at(3); w.cut = v.at(4);
  w.flag.assign(w.m, vector<int>(w.m, 0));
  size_t p = 5;
  for (int i = 0; i + 1 < w.m; i++) { w.kind.push_back(v.at(p++)); if (w.kind[i] == 0) w.set(i, i + 1, 1); }
  for (; p + 2 < v.size(); p += 3) w.set(v[p], v[p + 1], (v[p + 2] & 2) ? v[p + 2] | 1 : v[p + 2]);
  return w;
}

// number of neighbours in D already known
inline int degree(const World& w, int x) {
  int c = 0;
  for (int y = 0; y < w.m; y++) c += (w.flag[x][y] >> 1) & 1;
  if (x > 0 && w.kind[x - 1] == 2) c++;
  if (x + 1 < w.m && w.kind[x] == 2) c++;
  return c;
}

inline string encodeOne(const World& w, bool mirror) {
  auto at = [&](int x) { return mirror ? w.m - 1 - x : x; };
  vector<int> v = {w.m, min(at(w.l), at(w.r)), max(at(w.l), at(w.r)), mirror ? 1 - w.side : w.side, at(w.cut)};
  for (int i = 0; i + 1 < w.m; i++) v.push_back(w.kind[mirror ? w.m - 2 - i : i]);
  for (int a = 0; a < w.m; a++) for (int b = a + 1; b < w.m; b++) {
    int x = at(a), y = at(b), f = w.flag[x][y];
    if (!f || (b == a + 1 && f == 1)) continue;
    v.push_back(a); v.push_back(b); v.push_back(f);
  }
  string s; for (int x : v) s += (char)x;
  return s;
}

// drops implied "not in D" flags so that equal knowledge gives equal codes
inline World tidy(World w) {
  vector<int> d(w.m); for (int x = 0; x < w.m; x++) d[x] = degree(w, x);
  for (int x = 0; x < w.m; x++) for (int y = 0; y < w.m; y++)
    if ((w.flag[x][y] & 4) && (d[x] >= 2 || d[y] >= 2)) w.flag[x][y] &= ~4;
  return w;
}
inline string encode(const World& w0) { World w = tidy(w0); return min(encodeOne(w, false), encodeOne(w, true)); }

// false only if no P and D fit
inline bool possible(const World& w) {
  for (int x = 0; x < w.m; x++) {
    if (degree(w, x) > 2) return false;
    for (int y = 0; y < w.m; y++) if ((w.flag[x][y] & 6) == 6) return false;
  }
  vector<int> c(w.m); for (int x = 0; x < w.m; x++) c[x] = x;
  int parts = w.m; bool cycle = false;
  auto join = [&](int a, int b) {
    if (c[a] == c[b]) { cycle = true; return; }
    int from = c[a], to = c[b]; for (int& z : c) if (z == from) z = to; parts--;
  };
  for (int i = 0; i + 1 < w.m; i++) if (w.kind[i] == 2) join(i, i + 1);
  for (int x = 0; x < w.m; x++) for (int y = x + 1; y < w.m; y++) if (w.flag[x][y] & 2) join(x, y);
  return !cycle || parts == 1;
}

typedef vector<signed char> Path;
inline Path oriented(Path p) { if (p.front() > p.back()) reverse(p.begin(), p.end()); return p; }

struct Lemma { World w; int line; };
inline World mirror(const World& v) {
  World u = v; int m = v.m; u.l = m - 1 - v.r; u.r = m - 1 - v.l; u.side = 1 - v.side; u.cut = m - 1 - v.cut; reverse(u.kind.begin(), u.kind.end());
  for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) u.flag[a][b] = v.flag[m - 1 - a][m - 1 - b];
  return u;
}

inline bool reached(const World& w, const vector<int>& deg, const Path& p) {
  vector<int> pos(w.m); for (int i = 0; i < w.m; i++) pos[p[i]] = i;
  auto next = [&](int a, int b) { return abs(pos[a] - pos[b]) == 1; };
  for (int i = w.l; i < w.r; i++) if (!next(i, i + 1)) return false;   // A is kept
  if (w.flag[p[0]][p[w.m - 1]] & 1) return true;                          // a closed path: A grows
  for (int e : {w.l, w.r}) for (int y = 0; y < w.m; y++)
    if ((w.flag[e][y] & 2) && (y < w.l || y > w.r) && next(e, y)) return true;
  int gain = 0;
  for (int i = 0; i + 1 < w.m; i++) if (!next(i, i + 1)) {             // a removed step
    int f = w.flag[i][i + 1];
    if (!(f & 2) && ((f & 4) || deg[i] >= 2 || deg[i + 1] >= 2)) gain++;
  }
  for (int i = 0; i + 1 < w.m; i++) if (abs(p[i] - p[i + 1]) != 1 && !(w.flag[p[i]][p[i + 1]] & 2)) gain--;
  if (gain != 0) return gain > 0;
  // as many steps out of D: does a crossing of p cut A nearer to its fixed end?
  int s = p[0], t = p[w.m - 1], from = w.side ? w.cut : w.l, to = w.side ? w.r : w.cut;
  for (int i = 1; i + 2 < w.m; i++) {
    int a = p[i], b = p[i + 1], lo = min(a, b), hi = max(a, b);
    if (hi == lo + 1 && lo >= from && hi <= to && w.kind[lo] == 0 && (w.flag[s][b] & 1) && (w.flag[t][a] & 1)) return true;
  }
  return false;
}

// all paths reached by backbites along known edges; true if one of them is the goal
inline bool moves(const World& w, unordered_set<string>* all, size_t cap) {
  vector<int> deg(w.m); for (int x = 0; x < w.m; x++) deg[x] = degree(w, x);
  Path p; for (int i = 0; i < w.m; i++) p.push_back(i);
  vector<Path> q = {p}; unordered_set<string> seen = {string(p.begin(), p.end())};
  bool goal = false;
  for (size_t h = 0; h < q.size(); h++) {
    if (!goal && reached(w, deg, q[h])) { goal = true; if (!all) return true; }
    if (q.size() > cap) continue;
    for (int side = 0; side < 2; side++) {
      Path a = q[h]; if (side) reverse(a.begin(), a.end());
      for (int j = 2; j < w.m; j++) {
        if (!(w.flag[a[0]][a[j]] & 1)) continue;
        int lo = min(a[j - 1], a[j]), hi = max(a[j - 1], a[j]);
        if (hi == lo + 1 && w.kind[lo] != 0) continue;                  // a gap is never cut
        Path b = a; reverse(b.begin(), b.begin() + j); b = oriented(b);
        if (seen.insert(string(b.begin(), b.end())).second) q.push_back(b);
      }
    }
  }
  if (all) *all = seen;
  return goal;
}

// put new vertices in the gap i; kinds has one more entry than there are new vertices
inline World insert(const World& w, int i, const vector<int>& kinds) {
  int k = (int)kinds.size() - 1; auto to = [&](int x) { return x <= i ? x : x + k; };
  World v; v.m = w.m + k; v.l = to(w.l); v.r = to(w.r); v.side = w.side; v.cut = to(w.cut); v.flag.assign(v.m, vector<int>(v.m, 0));
  for (int x = 0; x < w.m; x++) for (int y = 0; y < w.m; y++) v.flag[to(x)][to(y)] = w.flag[x][y];
  v.kind.assign(w.kind.begin(), w.kind.begin() + i); v.kind.insert(v.kind.end(), kinds.begin(), kinds.end());
  v.kind.insert(v.kind.end(), w.kind.begin() + i + 1, w.kind.end());
  for (int j = 0; j <= k; j++) if (kinds[j] == 0) v.set(i + j, i + j + 1, 1);
  return v;
}

inline bool cases(const World& w, const string& how, vector<World>& out) {
  istringstream in(how); string name; in >> name; out.clear();
  auto keep = [&](const World& v) { if (possible(v)) out.push_back(v); };
  if (name == "edge") {
    int i; in >> i; if (i < 0 || i + 1 >= w.m || w.kind[i]) return false;
    World v = w; v.set(i, i + 1, 3); keep(v); v = w; v.set(i, i + 1, 4); keep(v); return true;
  }
  if (name == "step") {                                                 // the first step in the gap i, from one end
    int i; string side; in >> i >> side; if (i < 0 || i + 1 >= w.m || !w.kind[i]) return false; int k = w.kind[i];
    World v = w; v.kind[i] = 0; v.set(i, i + 1, k == 2 ? 3 : 1); keep(v);
    v = insert(w, i, side == "L" ? vector<int>{0, k} : vector<int>{k, 0}); if (k == 2) v.set(side == "L" ? i : i + 1, side == "L" ? i + 1 : i + 2, 3); keep(v);
    return true;
  }
  if (name == "gap") {
    int i; string side; in >> i >> side; if (i < 0 || i + 1 >= w.m || w.kind[i] != 1) return false;
    int a = side == "L" ? 2 : 1, b = side == "L" ? 1 : 2;
    World v = w; v.kind[i] = 2; keep(v);
    for (int x = 0; x < 2; x++) for (int y = 0; y < 2; y++) {
      vector<int> k; if (x) k.push_back(a); k.push_back(0); if (y) k.push_back(b);
      v = insert(w, i, k); v.set(i + x, i + x + 1, 4); keep(v);
    }
    return true;
  }
  if (name == "next") {
    int u; in >> u; if (u < 0 || u >= w.m || degree(w, u) >= 2) return false;
    for (int x = 0; x < w.m; x++) {
      if (x == u || (w.flag[u][x] & 6) || degree(w, x) >= 2) continue;
      int lo = min(u, x);
      if (abs(u - x) == 1 && w.kind[lo] == 1) {
        World v = w; v.kind[lo] = 0; v.set(u, x, 3); keep(v);           // empty gap
        v = insert(w, lo, u < x ? vector<int>{0, 1} : vector<int>{1, 0});
        v.set(lo, lo + 2, 3); keep(v);
      } else { World v = w; v.set(u, x, 3); keep(v); }
    }
    for (int i = 0; i + 1 < w.m; i++) if (w.kind[i] == 1)
      for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
        vector<int> k; if (a) k.push_back(1); k.push_back(0); k.push_back(0); if (b) k.push_back(1);
        World v = insert(w, i, k); v.set(u <= i ? u : u + (int)k.size() - 1, i + a + 1, 3); keep(v);
      }
    return true;
  }
  if (name == "cross") {
    vector<int> q; int x; while (in >> x) q.push_back(x);
    if ((int)q.size() != w.m) return false;
    unordered_set<string> all; moves(w, &all, 3000);
    Path p(q.begin(), q.end()); p = oriented(p); if (!all.count(string(p.begin(), p.end()))) return false;
    int s = q.front(), t = q.back();
    for (int j = 0; j + 1 < w.m; j++) {
      int a = q[j], b = q[j + 1], i = min(a, b), kd = abs(a - b) == 1 ? w.kind[i] : 0;
      if (!kd) { World v = w; if (s != b) v.set(s, b, 1); if (t != a) v.set(t, a, 1); keep(v); continue; }
      for (int c = 0; c < 2; c++) for (int d = 0; d < 2; d++) {         // cut inside the gap
        vector<int> k; if (c) k.push_back(kd); k.push_back(0); if (d) k.push_back(kd);
        World v = insert(w, i, k); int n = (int)k.size() - 1, lo = i + c, hi = lo + 1;
        if (kd == 2) v.set(lo, hi, 3);
        int s2 = s <= i ? s : s + n, t2 = t <= i ? t : t + n, a2 = a < b ? lo : hi, b2 = a < b ? hi : lo;
        if (s2 != b2) v.set(s2, b2, 1);
        if (t2 != a2) v.set(t2, a2, 1);
        keep(v);
      }
    }
    return true;
  }
  return false;
}

// the starting worlds, for every order of the named vertices
inline set<string> startingWorlds() {
  set<string> res;
  for (int n = 4; n <= 24; n++) for (int y = 2; y <= n - 2; y++) for (int z = 1; z <= n - 3; z++)
    for (int l = 0; l < n; l++) for (int r = l; r < n; r++) {
      if (l == 0 && r == n - 1) continue;
      set<int> s = {0, n - 1, y - 1, y, y + 1, z - 1, z, z + 1, l, r}; if (l) s.insert(l - 1); if (r < n - 1) s.insert(r + 1);
      vector<int> v(s.begin(), s.end()); bool small = true;
      for (size_t i = 0; i + 1 < v.size(); i++) small &= v[i + 1] - v[i] <= 2;
      if (!small) continue;
      for (int st = 0; st < 4; st++) {
        // what is known of the step x,x+1: 1 in D, 0 not in D, -1 nothing
        auto status = [&](int x, bool& bad) {
          int a = -1; auto say = [&](int e) { if (a >= 0 && a != e) bad = true; a = e; };
          if (x == y - 1 || x == z) say(1);
          if (l <= x && x < r && (x == y - 1 || x == z || x == y || x == z - 1)) say(1);
          if (x == l - 1 || x == r) say(0);
          if (x == y) say(st & 1);
          if (x == z - 1) say(st >> 1);
          return a;
        };
        World w; w.m = v.size(); w.flag.assign(w.m, vector<int>(w.m, 0)); bool bad = false;
        auto id = [&](int x) { return int(lower_bound(v.begin(), v.end(), x) - v.begin()); };
        w.l = id(l); w.r = id(r);
        for (int i = 0; i + 1 < w.m; i++) {
          int e = v[i + 1] == v[i] + 1 ? status(v[i], bad) : -1;
          if (e < 0) w.kind.push_back(v[i] >= l && v[i + 1] <= r ? 2 : 1);
          else { w.kind.push_back(0); w.set(i, i + 1, e ? 3 : 5); }
        }
        w.set(id(0), id(y), 3); w.set(id(n - 1), id(z), 3); w.set(id(0), id(n - 1), 4);
        if (!bad && possible(w)) {
          // the crossing of P: it cuts A (`Backbite.IsLoop.grow_of_crossing`)
          for (int i = w.l; i < w.r; i++) for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
            World u = w; int c = i;
            if (w.kind[i] == 0) { if (a || b) continue; }
            else { vector<int> k; if (a) k.push_back(2); k.push_back(0); if (b) k.push_back(2); u = insert(w, i, k); c = i + a; u.set(c, c + 1, 3); }
            u.set(0, c + 1, 1); u.set(u.m - 1, c, 1);
            if (possible(u)) for (u.side = 0; u.side < 2; u.side++) { u.cut = c + u.side; res.insert(encode(u)); }
          }
        }
      }
    }
  return res;
}
