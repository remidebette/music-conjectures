// Rows on d lines of notes (two steps, rail and rung), and what backbites need to take rungs away.
// k notes in a layer, m layers, turn t, as in Paths/BackbiteLayers.lean: note k*i + p is place p of layer i; rails go up a
// layer (from the last one to the first with p + t), rungs go to p + 1 and p - 1. The rails make d = gcd(k, t) lines.
// One layer is enough for a note clock: n 1 t has the rungs p + 1 and the rails p + t, so steps 2 and 3 on 20 notes are 20 1 14,
// place p being the note 3p (14 times 3 is 2).
// R = rungs of a row, h = distance of the lines of its ends round the d lines, level = R + h; L = rungs of a closed row.
// A row is BETTER than one of level G if its level is lower, or its ends are neighbours and it closes with at most
// max(G, 2(d-1)) rungs, or it has d - 1 rungs. Searches and counts, not proof. notes/problems/arxiv-2610.05068.md uses them.
//
// Build:  g++ -O2 -std=c++17 -o out/backbite_levels scripts/backbite_levels.cpp
// Use:    out/backbite_levels MODE k m t [options]; a search stops after 200 000 rows and is then counted as "cut"
//   stuck  k m t               every row from note 0 of level above d: is there a way to a lower level, or to a closed row with
//                              at most G rungs, that never goes above G?                      stuck 3 10 0
//   ladder k m t [seconds]     from each row, only rails, its own rungs and all rungs between two neighbouring lines, one of
//                              them the line of an end; is a better row reached? every row from note 0, or random rows for
//                              that many seconds                                            ladder 8 3 4 | ladder 12 5 2 60
//   extra  k m t               rows from the input, one a line: only rails, its own rungs and one more rung, any; then two
//                              more, any                                                       extra 12 5 2 < row.txt
//   way    k m t               rows from the input: fewest backbites to a better row with levels up to G, G + 2, G + 4
//   open   k m t seconds       random open rows: the least e such that a way with levels up to G + e leads to a closed row with
//                              at most max(G, 2(d-1)) rungs, or max(G - 1, 2(d-1)) if h >= 2, or to a row with d - 1 rungs
//   low    k m t seconds       random closed rows with at most 2(d-1) rungs: the least e for a row with d - 1 rungs
#include <bits/stdc++.h>
using namespace std;
typedef vector<short> Row;
int k, m, t, n, d, nb[1024][4];  // neighbours: 0, 1 by a rail, 2, 3 by a rung
const size_t CAP = 200000;
chrono::steady_clock::time_point t0;
double now() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); }

bool rail(int a, int b) { return nb[a][0] == b || nb[a][1] == b; }
bool near(int a, int b) { return rail(a, b) || nb[a][2] == b || nb[a][3] == b; }
int line(int v) { return v % k % d; }
int rungs(const Row &r) { int c = 0; for (int i = 0; i + 1 < n; i++) c += !rail(r[i], r[i + 1]); return c; }
int apart(const Row &r) { int h = abs(line(r[0]) - line(r[n - 1])); return min(h, d - h); }
int level(const Row &r) { return rungs(r) + apart(r); }
int closedRungs(const Row &r) { return near(r[0], r[n - 1]) ? rungs(r) + !rail(r[0], r[n - 1]) : INT_MAX; }
Row canon(Row r) { if (r[0] > r[n - 1]) reverse(r.begin(), r.end()); return r; }
struct Hash { size_t operator()(const Row &r) const { size_t h = 1469598103934665603ull; for (int x : r) h = (h ^ x) * 1099511628211ull; return h; } };

typedef array<array<bool, 4>, 1024> Allowed;
struct Result { int steps = -1, top = 0; size_t seen = 0; bool cut = false; };  // steps -1: no good row

// breadth first from r, levels up to `most`, edges `on` (all of them if null), until good(row)
Result search(const Row &r, int most, const Allowed *on, const function<bool(const Row &)> &good) {
  Result o; if (good(r)) { o.steps = 0; o.top = level(r); return o; }
  unordered_set<Row, Hash> S; vector<Row> Q; vector<pair<int, int>> I;
  Q.push_back(canon(r)); S.insert(Q[0]); I.push_back({0, level(r)});
  for (size_t i = 0; i < Q.size(); i++) {
    if (Q.size() > CAP) { o.cut = true; break; }
    Row u = Q[i]; auto [s, top] = I[i];
    for (int e = 0; e < 2; e++) {
      if (e) reverse(u.begin(), u.end());
      for (int q = 0; q < 4; q++) if (!on || (*on)[u[0]][q]) {
        int p = find(u.begin(), u.end(), nb[u[0]][q]) - u.begin(); if (p < 2) continue;
        Row z = u; reverse(z.begin(), z.begin() + p); int f = level(z); if (f > most) continue;
        if (good(z)) { o.steps = s + 1; o.top = max(top, f); o.seen = Q.size(); return o; }
        z = canon(z); if (S.insert(z).second) { Q.push_back(z); I.push_back({s + 1, max(top, f)}); }
      }
    }
  }
  o.seen = Q.size(); return o;
}

// better than level G, with the closing edge among the allowed ones
bool better(const Row &z, int G, const Allowed *on) {
  if (level(z) < G || rungs(z) == d - 1) return true;
  if (closedRungs(z) > max(G, 2 * (d - 1))) return false;
  if (!on) return true;
  for (int q = 0; q < 4; q++) if (nb[z[0]][q] == z[n - 1] && (*on)[z[0]][q]) return true;
  return false;
}
Allowed own(const Row &r) {
  Allowed on; for (int v = 0; v < n; v++) on[v] = {true, true, false, false};
  for (int i = 0; i + 1 < n; i++) for (int q = 2; q < 4; q++) if (nb[r[i]][q] == r[i + 1]) on[r[i]][q] = on[r[i + 1]][5 - q] = true;
  return on;
}
void allow(Allowed &on, int v) { on[v][2] = true; on[nb[v][2]][3] = true; }  // the rung from v to the next place
void print(const Row &r) { for (int x : r) printf(" %d", x); puts(""); }

// every row that starts at note 0
Row P; bool used[1024];
void every(int v, const function<void(const Row &)> &f) {
  if ((int)P.size() == n) { f(P); return; }
  int one = 0;
  for (int w = 0; w < n; w++) if (!used[w]) {  // a free note needs room: at most one of them can be the last note
    int c = 0; for (int q = 0; q < 4; q++) c += !used[nb[w][q]] || nb[w][q] == v;
    if (!c || (c == 1 && ++one > 1)) return;
  }
  for (int q = 0; q < 4; q++) { int y = nb[v][q]; if (used[y]) continue; used[y] = true; P.push_back(y); every(y, f); P.pop_back(); used[y] = false; }
}
// random rows, with a taste for low levels that changes from walk to walk
void randomRows(double seconds, const function<void(const Row &)> &f) {
  mt19937 g(k * 1000 + m * 10 + t);
  while (now() < seconds) {
    Row r; int l = 0; for (int j = 0; j < m; j++) for (int q = 0; q < k; q++) { r.push_back(j * k + l); if (q < k - 1) l = (l + 1) % k; }
    double be = 0.2 + (g() % 100) / 40.0;
    for (int it = 0; it < 3000 && now() < seconds; it++) {
      for (int q = 0; q < n; q++) {
        if (g() & 1) reverse(r.begin(), r.end());
        int p = find(r.begin(), r.end(), nb[r[0]][g() & 3]) - r.begin(); if (p < 2) continue;
        Row s = r; reverse(s.begin(), s.begin() + p); int x = level(r), y = level(s);
        if (y <= x || (g() % 100000) / 1e5 < exp(-be * (y - x))) r = s;
      }
      f(r);
    }
  }
}
void readRows(const function<void(const Row &)> &f) {
  string s; while (getline(cin, s)) {
    stringstream ss(s); Row r; int x; while (ss >> x) r.push_back(x);
    vector<bool> in(n); bool ok = (int)r.size() == n;
    for (size_t i = 0; ok && i < r.size(); i++) { ok = r[i] >= 0 && r[i] < n && !in[r[i]] && (!i || near(r[i - 1], r[i])); if (ok) in[r[i]] = true; }
    if (ok) f(r); else if (!r.empty()) puts("not a row, skipped");
  }
}

int main(int c, char **a) {
  if (c < 5) { fputs("usage: see the top of scripts/backbite_levels.cpp\n", stderr); return 1; }
  string mode = a[1]; k = atoi(a[2]); m = atoi(a[3]); t = ((atoi(a[4]) % k) + k) % k; n = k * m; d = t ? __gcd(k, t) : k;
  double seconds = c > 5 ? atof(a[5]) : 0; if (n > 1024 || k < 2 || m < 1) return 1;
  for (int v = 0; v < n; v++) {
    int i = v / k, p = v % k;
    nb[v][0] = i < m - 1 ? v + k : (p + t) % k; nb[v][1] = i ? v - k : (m - 1) * k + (p + k - t) % k;
    nb[v][2] = i * k + (p + 1) % k; nb[v][3] = i * k + (p + k - 1) % k;
    if (set<int>(nb[v], nb[v] + 4).size() < 4) { fputs("two neighbours of a note are the same\n", stderr); return 1; }
  }
  t0 = chrono::steady_clock::now();
  printf("%s: %d notes, k %d m %d t %d, %d lines\n", mode.c_str(), n, k, m, t, d);
  long total = 0, bad = 0, cut = 0; Row first; auto note = [&](const Row &r) { if (!bad++) first = r; };
  if (mode == "stuck") {
    map<array<int, 2>, long> T; used[0] = true; P.push_back(0);
    every(0, [&](const Row &r) {
      total++; int G = level(r); if (G <= d) return;
      Result o = search(r, G, nullptr, [&](const Row &z) { return level(z) < G || closedRungs(z) <= G; });
      if (o.cut) cut++; else if (o.steps < 0) { note(r); T[{G, (int)o.seen}]++; }
    });
    printf("%ld rows, %ld stuck, %ld cut\n", total, bad, cut);
    for (auto &x : T) printf("  level %d, %d rows reached: %ld\n", x.first[0], x.first[1], x.second);
  } else if (mode == "ladder") {
    int top = 0, steps = 0;
    auto f = [&](const Row &r) {
      total++; if (rungs(r) == d - 1) return;
      int G = level(r); set<int> C; for (int e : {r[0], r[n - 1]}) { C.insert(line(e)); C.insert((line(e) + d - 1) % d); }
      bool ok = false, cu = false;
      for (int l : C) {
        Allowed on = own(r); for (int v = 0; v < n; v++) if (line(v) == l) allow(on, v);
        Result o = search(r, INT_MAX, &on, [&](const Row &z) { return better(z, G, &on); });
        if (o.steps >= 0) { ok = true; top = max(top, o.top - G); steps = max(steps, o.steps); break; }
        cu |= o.cut;
      }
      if (!ok) { if (cu) cut++; else note(r); }
    };
    if (seconds > 0) randomRows(seconds, f); else { used[0] = true; P.push_back(0); every(0, f); }
    printf("%ld rows%s, %ld without a way, %ld cut; longest way used %d, highest level G + %d\n", total, seconds > 0 ? " (random)" : "", bad, cut, steps, top);
  } else if (mode == "extra") {
    readRows([&](const Row &r) {
      int G = level(r); Allowed O = own(r); vector<int> F; for (int v = 0; v < n; v++) if (!O[v][2]) F.push_back(v);
      auto works = [&](const Allowed &on) { return search(r, INT_MAX, &on, [&](const Row &z) { return better(z, G, &on); }).steps >= 0; };
      long one = 0, two = 0, pairs = 0;
      for (int v : F) { Allowed on = O; allow(on, v); one += works(on); }
      for (size_t i = 0; i < F.size(); i++) for (size_t j = 0; j < i; j++) { Allowed on = O; allow(on, F[i]); allow(on, F[j]); two += works(on); pairs++; }
      printf("level %d: one more rung, %ld of %zu work; two more, %ld of %ld work\n", G, one, F.size(), two, pairs);
    });
    return 0;
  } else if (mode == "way") {
    readRows([&](const Row &r) {
      int G = level(r); printf("rungs %d, level %d:", rungs(r), G);
      for (int e = 0; e <= 4; e += 2) { Result o = search(r, G + e, nullptr, [&](const Row &z) { return better(z, G, nullptr); });
        if (o.cut) printf(" G+%d cut;", e); else if (o.steps < 0) printf(" G+%d no way, %zu rows reached;", e, o.seen); else printf(" G+%d %d backbites;", e, o.steps); }
      puts("");
    });
    return 0;
  } else if (mode == "open" || mode == "low") {
    if (seconds <= 0) { fputs("give a number of seconds\n", stderr); return 1; }
    map<int, long> T; unordered_set<Row, Hash> seen;
    randomRows(seconds, [&](const Row &r) {
      if (!seen.insert(canon(r)).second) return;
      int G = level(r), most = 2 * (d - 1), start = G; function<bool(const Row &)> good;
      if (mode == "open") { int w = max(apart(r) >= 2 ? G - 1 : G, most); good = [w](const Row &z) { return closedRungs(z) <= w || rungs(z) == d - 1; }; }
      else { if (closedRungs(r) > most) return; start = max(G, closedRungs(r)); good = [](const Row &z) { return rungs(z) == d - 1; }; }
      total++; bool cu = false;
      for (int e = 0; e <= 4; e++) { Result o = search(r, start + e, nullptr, good); if (o.steps >= 0) { T[e]++; return; } if (o.cut) { cu = true; break; } }
      if (cu) cut++; else note(r);
    });
    printf("%ld different rows, %ld without a way up to G + 4, %ld cut;", total, bad, cut); for (auto &x : T) printf(" G+%d: %ld", x.first, x.second); puts("");
  } else { fputs("unknown mode\n", stderr); return 1; }
  if (bad) { printf("  first one:"); print(first); }
}
