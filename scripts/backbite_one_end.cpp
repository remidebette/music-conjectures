// Rows (Hamiltonian paths) of n notes with the steps p and q, one end fixed: only the other end makes backbites.
// Is every row still linked to every other one with the same fixed end, and on which notes can the moving end stand?
// Computation, not proof: notes/problems/arxiv-2610.05068.md, "One end fixed".
//
// Build:  g++ -O2 -std=c++17 -o out/backbite_one_end scripts/backbite_one_end.cpp
// Use:    out/backbite_one_end all 7 17                every pair of steps with four neighbours, up to a unit, all rows
//         out/backbite_one_end ring 20 1 5             one pair, all rows
//         out/backbite_one_end strip 1 6 13            the notes 0 to 13 in a line, no ring; the row begins at 0
//         out/backbite_one_end sample 200 1 5 300      300 random rows: does a random walk of the end meet all notes it can?
// The end keeps its colour, odd or even, when n is even and p and q are odd: then it can stand on half of the notes.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
static int n, p, q; static bool ring; static vector<vector<int>> nb; static vector<string> rows; static string row; static vector<char> used;
static void graph() { nb.assign(n, {}); for (int v = 0; v < n; v++) { set<int> s; for (int d : {p, -p, q, -q}) { int w = v + d; if (ring) w = (w % n + n) % n; if (w >= 0 && w < n) s.insert(w); } nb[v].assign(s.begin(), s.end()); } }
// all rows from the note 0; a branch stops when two notes left have one way in, or one has none
static void go(int v) {
    if ((int)row.size() == n) { rows.push_back(row); return; }
    for (int w : nb[v]) if (!used[w]) {
        used[w] = 1; int one = 0; bool ok = true;
        for (int u : nb[v]) if (!used[u]) { int k = 0; for (int x : nb[u]) k += !used[x] || x == w; if (!k || (k == 1 && ++one > 1)) ok = false; }
        if (ok) { row.push_back((char)w); go(w); row.pop_back(); }
        used[w] = 0; } }
static bool colours() { return p % 2 && q % 2 && (n % 2 == 0 || !ring); }
static bool all_rows() {
    graph(); rows.clear(); row = string(1, 0); used.assign(n, 0); used[0] = 1; go(0);
    unordered_map<string, int> id; for (size_t i = 0; i < rows.size(); i++) id[rows[i]] = i;
    vector<char> seen(rows.size()); int groups = 0, begins = 0; size_t fewest = n;
    for (size_t r = 0; r < rows.size(); r++) if (!seen[r]) {
        groups++; seen[r] = 1; vector<int> st{(int)r}; set<int> ends; bool first = false;
        while (!st.empty()) { string t = rows[st.back()]; st.pop_back(); ends.insert(t.back()); first |= t[1] == p;
            for (int y : nb[(int)t.back()]) { size_t j = t.find((char)y); if (j + 2 >= t.size()) continue; string u = t.substr(0, j + 1) + string(t.rbegin(), t.rend() - j - 1); int k = id.at(u); if (!seen[k]) { seen[k] = 1; st.push_back(k); } } }
        fewest = min(fewest, ends.size()); begins += first; }
    int most = colours() ? n / 2 : n - 1;
    printf("%s %d notes, steps %d %d: %zu rows, %d groups; ends met by a group: at least %zu of %d", ring ? "ring" : "strip", n, p, q, rows.size(), groups, fewest, most);
    if (!ring) printf("; %d groups have a row that begins with a step of %d", begins, p);
    puts(""); return groups == 1; }
static int sample(int count) {
    mt19937 rnd(1); vector<int> r(n), at(n); int k = n / gcd(n, p), step[4] = {p, n - p, q, n - q}, bad = 0, want = colours() ? n / 2 : n - 1;
    for (int i = 0; i < n; i++) r[i] = (int)((((long)p * i + (long)(q - p) * (i / k)) % n + n) % n);
    auto mark = [&] { for (int i = 0; i < n; i++) at[r[i]] = i; }; mark();
    auto move = [&] { int j = at[(r[0] + step[rnd() % 4]) % n]; for (int a = 0, b = j - 1; a < b; a++, b--) { swap(r[a], r[b]); at[r[a]] = a; at[r[b]] = b; } };
    for (int c = 0; c < count; c++) { for (int i = 0; i < 20 * n; i++) { move(); if (i % 50 == 0 && rnd() % 2) { r = vector<int>(r.rbegin(), r.rend()); mark(); } }
        set<int> s{r[0]}; for (long i = 0; i < 400L * n * n && (int)s.size() < want; i++) { move(); s.insert(r[0]); } bad += (int)s.size() < want; }
    printf("ring %d notes, steps %d %d: %d random rows, the end did not meet all %d notes for %d\n", n, p, q, count, want, bad); return bad; }
int main(int c, char **v) {
    string m = c > 1 ? v[1] : ""; ring = m != "strip"; auto a = [&](int i) { return atoi(v[i]); };
    if (m == "ring" && c > 4) { n = a(2); p = a(3); q = a(4); return !all_rows(); }
    if (m == "strip" && c > 4) { p = a(2); q = a(3); n = a(4) + 1; return !all_rows(); }
    if (m == "sample" && c > 5) { n = a(2); p = a(3); q = a(4); return sample(a(5)) > 0; }
    if (m == "all" && c > 3) { int kinds = 0, one = 0;
        for (n = a(2); n <= a(3); n++) { set<pair<int, int>> done; for (int x = 1; 2 * x < n; x++) for (int y = x + 1; 2 * y < n; y++) { if (gcd(gcd(x, y), n) != 1) continue; pair<int, int> best{n, n};
            for (int u = 1; u < n; u++) if (gcd(u, n) == 1) { int s = min(x * u % n, n - x * u % n), t = min(y * u % n, n - y * u % n); best = min(best, {min(s, t), max(s, t)}); }
            if (done.insert(best).second) { p = best.first; q = best.second; kinds++; one += all_rows(); } } }
        printf("%d kinds, one group for %d\n", kinds, one); return kinds != one; }
    puts("see the header"); return 1; }
