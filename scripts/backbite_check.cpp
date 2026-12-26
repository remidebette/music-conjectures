// Checks a certificate of the growth of one common stretch, written by backbite_prove.cpp; the
// statement, the worlds and the questions are described in backbite_cases.h, whose code both share.
//
// Part 1 checks the lines and the roots. Part 2 plays the certificate on random concrete P and D with
// random crossings: the true answer to each question must be among its cases.
//
// Build:  g++ -O2 -std=c++17 -pthread -o out/backbite_check scripts/backbite_check.cpp
// Use:    out/backbite_check certificate [threads] [random games] [largest n]
#include "backbite_cases.h"

int main(int argc, char** argv) {
  ifstream in(argv[1]); int threads = argc > 2 ? atoi(argv[2]) : 4; long games = argc > 3 ? atol(argv[3]) : 0; int big = argc > 4 ? atoi(argv[4]) : 30;
  vector<pair<string, string>> lines; unordered_map<string, int> where; string line; int listed = 0;
  while (getline(in, line)) {
    if (!line.empty() && line.back() == '\r') line.pop_back();
    size_t sp = line.find(' '); string a = line.substr(0, sp), b = line.substr(sp + 1);
    if (a == "root") { listed++; continue; }
    string raw = encode(decode(a));
    if (!where.count(raw)) { where[raw] = lines.size(); lines.push_back({a, b}); }
  }
  set<string> st = startingWorlds();
  auto hex = [](const string& s) { string h; char b[3]; for (unsigned char c : s) { snprintf(b, 3, "%02x", c); h += b; } return h; };
  atomic<size_t> nx{0}; atomic<long> bad{0}, total{0}; vector<thread> th; mutex mu;
  for (int t = 0; t < threads; t++) th.emplace_back([&] {
    for (size_t i; (i = nx++) < lines.size();) {
      World w = decode(lines[i].first); const string& how = lines[i].second; string why;
      if (how == "moves") { if (!moves(w, nullptr, 4000)) why = "moves do not close it"; }
      else {
        vector<World> cs; if (!cases(w, how, cs)) why = "bad question";
        else for (auto& c : cs) { total++; auto it = where.find(encode(c)); if (it != where.end() && it->second < (int)i) continue; if (!moves(c, nullptr, 4000)) { why = "a case is not closed"; break; } }
      }
      if (!why.empty() && bad++ < 5) { lock_guard<mutex> g(mu); printf("line %zu: %s (%s)\n", i, why.c_str(), how.c_str()); }
    }
  });
  for (auto& x : th) x.join();
  printf("lines %zu, cases %ld, bad lines %ld\n", lines.size(), total.load(), bad.load());
  int closed = 0;
  for (auto& s : st) { string h; char b[3]; for (unsigned char c : s) { snprintf(b, 3, "%02x", c); h += b; } if (where.count(s) || moves(decode(h), nullptr, 4000)) closed++; }
  printf("starting worlds %zu (listed %d), closed %d\n", st.size(), listed, closed);
  if (!games) return bad || closed < (int)st.size();

  // Part 2. Concrete: P is 0..n-1, D is given by dn[x] = its two neighbours of x.
  atomic<long> left{games}, won{0}, lost{0}, unknown{0}, asked{0}; vector<thread> tg;
  for (int t = 0; t < threads; t++) tg.emplace_back([&, t] {
    mt19937 R(100 + t);
    while (left > 0) {
      int n = 6 + R() % (big - 5), k = 2 + R() % 8; if (k > n / 2) continue;
      vector<int> cut = {0, n}; while ((int)cut.size() < k + 1) { int c = 1 + R() % (n - 1); if (!count(cut.begin(), cut.end(), c)) cut.push_back(c); }
      sort(cut.begin(), cut.end()); vector<int> blocks(k); for (int i = 0; i < k; i++) blocks[i] = i; shuffle(blocks.begin(), blocks.end(), R);
      vector<int> d; for (int b : blocks) { vector<int> x; for (int i = cut[b]; i < cut[b + 1]; i++) x.push_back(i); if (R() & 1) reverse(x.begin(), x.end()); d.insert(d.end(), x.begin(), x.end()); }
      vector<vector<int>> dn(n); for (int i = 0; i < n; i++) { dn[d[i]].push_back(d[(i + 1) % n]); dn[d[(i + 1) % n]].push_back(d[i]); }
      auto inD = [&](int a, int b) { return dn[a][0] == b || dn[a][1] == b; };
      if (inD(0, n - 1)) continue;
      vector<int> ys, zs; bool ok = true;
      for (int x : dn[0]) if (x >= 2) { ys.push_back(x); ok &= inD(x - 1, x); }
      for (int x : dn[n - 1]) if (x <= n - 3) { zs.push_back(x); ok &= inD(x, x + 1); }
      if (!ok || ys.empty() || zs.empty()) continue;
      int y = ys[R() % ys.size()], z = zs[R() % zs.size()], l = R() % n, r = l;
      while (l && inD(l - 1, l)) l--; while (r + 1 < n && inD(r, r + 1)) r++;
      if (left-- <= 0) break;
      set<pair<int, int>> G; auto edge = [&](int a, int b) { return abs(a - b) == 1 || inD(a, b) || G.count({min(a, b), max(a, b)}); };
      set<int> s = {0, n - 1, y - 1, y, y + 1, z - 1, z, z + 1, l, r}; if (l) s.insert(l - 1); if (r < n - 1) s.insert(r + 1);
      if (l == r) { won++; continue; }                                   // no crossing cuts A
      int at = l + R() % (r - l); s.insert(at); s.insert(at + 1); G.insert({0, at + 1}); G.insert({at, n - 1});
      vector<int> e(s.begin(), s.end());
      auto fits = [&](const World& w) {                                  // does the world describe P, D, A at e?
        if (w.m != (int)e.size() || e[w.l] != l || e[w.r] != r) return false;
        for (int i = 0; i + 1 < w.m; i++) { if (w.kind[i] == 0 && e[i + 1] != e[i] + 1) return false; if (w.kind[i] == 2) for (int x = e[i]; x < e[i + 1]; x++) if (!inD(x, x + 1)) return false; }
        for (int a = 0; a < w.m; a++) for (int b = a + 1; b < w.m; b++) { int f = w.flag[a][b]; if ((f & 1) && !edge(e[a], e[b])) return false; if ((f & 2) && !inD(e[a], e[b])) return false; if ((f & 4) && inD(e[a], e[b])) return false; }
        return true;
      };
      World w; bool have = false;
      for (auto& c : st) { string h; char b[3]; for (unsigned char ch : c) { snprintf(b, 3, "%02x", ch); h += b; } World v = decode(h); if (fits(v)) { w = v; have = true; break; }
        // the mirror image
        World u = mirror(v); if (fits(u)) { w = u; have = true; break; } }
      if (!have) { if (lost++ < 3) printf("no starting world fits n=%d\n", n); continue; }
      while (true) {
        if (moves(w, nullptr, 4000)) { won++; break; }
        string code = encode(w); auto it = where.find(code); if (it == where.end()) { unknown++; break; }
        World c = decode(lines[it->second].first);                       // same world, maybe mirrored
        if (!fits(c)) { // turn the concrete picture round
          for (int& x : e) x = n - 1 - x; reverse(e.begin(), e.end()); vector<vector<int>> d2(n); for (int x = 0; x < n; x++) for (int v : dn[x]) d2[n - 1 - x].push_back(n - 1 - v); dn = d2;
          set<pair<int, int>> G2; for (auto& g : G) G2.insert({n - 1 - g.second, n - 1 - g.first}); G = G2; int l2 = n - 1 - r; r = n - 1 - l; l = l2;
          if (!fits(c)) { if (lost++ < 3) printf("stored world does not fit\n"); break; } }
        w = c; asked++; istringstream qs(lines[it->second].second); string name; qs >> name; set<int> ne(e.begin(), e.end());
        if (name == "gap") { int i; string side; qs >> i >> side; vector<int> st2; for (int x = e[i]; x < e[i + 1]; x++) if (!inD(x, x + 1)) st2.push_back(x); if (!st2.empty()) { int x = side == "L" ? st2.front() : st2.back(); ne.insert(x); ne.insert(x + 1); } }
        else if (name == "step") { int i; string side; qs >> i >> side; ne.insert(side == "L" ? e[i] + 1 : e[i + 1] - 1); }
        else if (name == "next") {
          int u; qs >> u; vector<int> can; for (int x : dn[e[u]]) { bool kn = false; for (int v = 0; v < w.m; v++) kn |= e[v] == x && (w.flag[u][v] & 2); if (u + 1 < w.m && w.kind[u] == 2 && x == e[u] + 1) kn = true; if (u && w.kind[u - 1] == 2 && x == e[u] - 1) kn = true; if (!kn) can.push_back(x); }
          int x = can[R() % can.size()]; if (!ne.count(x)) { ne.insert(x); ne.insert(x - 1); ne.insert(x + 1); }
          else { int v = lower_bound(e.begin(), e.end(), x) - e.begin(); if (abs(v - u) == 1 && w.kind[min(u, v)] == 1 && abs(x - e[u]) > 1) ne.insert(e[u] + (x > e[u] ? 1 : -1)); }
        } else if (name == "cross") {
          vector<int> q, full; int x; while (qs >> x) q.push_back(x);
          for (int j = 0; j < w.m; j++) { full.push_back(e[q[j]]); if (j + 1 < w.m && abs(q[j] - q[j + 1]) == 1 && w.kind[min(q[j], q[j + 1])]) { int a = e[q[j]], b = e[q[j + 1]], dir = a < b ? 1 : -1; for (int v = a + dir; v != b; v += dir) full.push_back(v); } }
          if ((int)full.size() != n) { if (lost++ < 3) printf("path misses vertices\n"); break; }
          // prefer a crossing among the edges present, else a random one is added
          vector<int> pres; for (int j = 0; j + 1 < n; j++) if (edge(full[0], full[j + 1]) && edge(full[n - 1], full[j])) pres.push_back(j);
          int j = !pres.empty() ? pres[R() % pres.size()] : R() % (n - 1); int a = full[j], b = full[j + 1], s2 = full[0], t2 = full[n - 1];
          if (s2 != b) G.insert({min(s2, b), max(s2, b)}); if (t2 != a) G.insert({min(t2, a), max(t2, a)}); ne.insert(a); ne.insert(b);
        }
        vector<World> cs; cases(w, lines[it->second].second, cs); e.assign(ne.begin(), ne.end()); bool f = false; for (auto& v : cs) if (fits(v)) { w = v; f = true; break; }
        if (!f) { if (lost++ < 3) printf("no case fits the answer to: %s\n", lines[it->second].second.c_str()); break; }
      }
    }
  });
  for (auto& x : tg) x.join();
  printf("games: goal reached %ld, world not in the certificate %ld, no case fits %ld (questions asked %ld)\n", won.load(), unknown.load(), lost.load(), asked.load());
  return bad || lost || closed < (int)st.size();
}
