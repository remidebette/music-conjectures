// Backbites on every small graph with a given number of neighbours at each vertex: are all rows (Hamiltonian paths)
// linked, and does it depend on how well the graph is connected?  And a search for traps: a piece of such a graph
// that the moving end of a row never leaves.
// Computation, not proof: notes/problems/arxiv-2610.05068.md, "Every graph with four neighbours".
//
// The graphs come on standard input, one per line in graph6, for instance from nauty's geng
// (B. D. McKay and A. Piperno, "Practical graph isomorphism, II", J. Symbolic Comput. 60 (2014) 94-112):
//         geng -c -d4 -D4 13 | out/backbite_regular census both
// Build:  g++ -O2 -std=c++17 -o out/backbite_regular scripts/backbite_regular.cpp
// Use:    out/backbite_regular census            per connectivity: graphs, and those whose rows are not all linked
//         out/backbite_regular census both       also with one end held: rows with the same held end not all linked
//         out/backbite_regular census two 2      only the graphs that removing at most 2 vertices disconnects
//         out/backbite_regular trap              H less an edge uv: rows from u whose moving end is never v
//         out/backbite_regular trap4             H less a vertex z: rows from a neighbour u of z whose moving end is
//                                                never a neighbour of z
// Connectivity: the least number of vertices whose removal disconnects the graph, counted up to 4.
// A trap printed by `trap`: glue two copies of H less uv by the edges u u' and v v'; if rows through v v' exist too,
// the rows of the glued graph are not all linked (scripts/backbite_two_doors.py is the smallest case with no cut vertex).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef unsigned long long u64;
static int n, len; static vector<vector<int>> nb; static vector<unsigned char> rows; static long long count_; static unsigned char cur[64]; static u64 gone;
static vector<int> parent_; static int find(int x) { while (parent_[x] != x) { parent_[x] = parent_[parent_[x]]; x = parent_[x]; } return x; }
static bool edge_gone(int a, int b, int u, int v) { return (a == u && b == v) || (a == v && b == u); }
static long long lookup(const unsigned char* p) { long long lo = 0, hi = count_ - 1; while (lo <= hi) { long long m = (lo + hi) / 2; int c = memcmp(&rows[m * len], p, len); if (!c) return m; if (c < 0) lo = m + 1; else hi = m - 1; } fprintf(stderr, "row not found\n"); exit(2); }
static void read_graph(const string& line) { n = line[0] - 63; nb.assign(n, {}); int t = 0; for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, t++) if (((line[1 + t / 6] - 63) >> (5 - t % 6)) & 1) { nb[i].push_back(j); nb[j].push_back(i); } }
// rows of the vertices not in `gone`, without the edge uv; whole = each row once (smaller end first), else rows from cur[0]
static void go(int d, u64 used, bool whole, int u, int v) {
    if (d == len) { if (!whole || cur[0] < cur[len - 1]) { rows.insert(rows.end(), cur, cur + len); count_++; } return; }
    for (int w : nb[cur[d - 1]]) if (!((used | gone) >> w & 1) && !edge_gone(cur[d - 1], w, u, v)) { cur[d] = w; go(d + 1, used | 1ULL << w, whole, u, v); } }
static bool connected_without(u64 rem) { int s = -1, all = 0; for (int i = 0; i < n; i++) if (!(rem >> i & 1)) { all++; if (s < 0) s = i; } if (all <= 1) return true;
    u64 seen = 1ULL << s; vector<int> st{s}; int got = 1; while (!st.empty()) { int x = st.back(); st.pop_back(); for (int w : nb[x]) if (!((rem | seen) >> w & 1)) { seen |= 1ULL << w; st.push_back(w); got++; } } return got == all; }
static int connectivity() { if (!connected_without(0)) return 0;
    for (int a = 0; a < n; a++) if (!connected_without(1ULL << a)) return 1;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) if (!connected_without(1ULL << a | 1ULL << b)) return 2;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) if (!connected_without(1ULL << a | 1ULL << b | 1ULL << c)) return 3;
    return 4; }
// groups of all rows under backbites; held: an oriented row keeps its last vertex, answer = most groups for one held end
static long long groups(bool held) { long long size = held ? 2 * count_ : count_; parent_.resize(size); iota(parent_.begin(), parent_.end(), 0); vector<unsigned char> p(n), q(n), pos(n), c(n);
    for (long long r = 0; r < count_; r++) for (int o = 0; o < 2; o++) { for (int i = 0; i < n; i++) { p[i] = rows[r * n + (o ? n - 1 - i : i)]; pos[p[i]] = i; }
        for (int w : nb[p[0]]) { int i = pos[w]; if (i < 2) continue; for (int k = 0; k < i; k++) q[k] = p[i - 1 - k]; for (int k = i; k < n; k++) q[k] = p[k];
            bool rev = q[0] > q[n - 1]; for (int k = 0; k < n; k++) c[k] = rev ? q[n - 1 - k] : q[k]; long long id = lookup(c.data());
            int a = find(held ? 2 * r + o : r), b = find(held ? 2 * id + rev : id); if (a != b) parent_[a] = b; } }
    if (!held) { long long g = 0; for (long long x = 0; x < size; x++) g += find(x) == x; return g; }
    vector<set<int>> per(n); for (long long r = 0; r < count_; r++) for (int o = 0; o < 2; o++) per[rows[r * n + (o ? 0 : n - 1)]].insert(find(2 * r + o));
    size_t most = 0; for (auto& s : per) most = max(most, s.size()); return most; }
static int census(bool both, int kmax) { string line; long long all[5] = {}, tested[5] = {}, none[5] = {}, split[5] = {}, split_held[5] = {};
    while (getline(cin, line)) if (!line.empty()) { read_graph(line); int k = connectivity(); all[k]++; if (k > kmax) continue;
        rows.clear(); count_ = 0; len = n; gone = 0; for (int s = 0; s < n; s++) { cur[0] = s; go(1, 1ULL << s, true, -1, -1); }
        tested[k]++; if (!count_) { none[k]++; continue; }
        long long g = groups(false); if (g > 1) { split[k]++; printf("not linked: connectivity %d, %s, %lld rows in %lld groups\n", k, line.c_str(), count_, g); }
        if (both) { long long h = groups(true); if (h > 1) { split_held[k]++; printf("not linked with one end held: connectivity %d, %s, %lld rows, %lld groups for one held end\n", k, line.c_str(), count_, h); } } }
    for (int k = 0; k < 5; k++) if (all[k]) { printf("connectivity %d: %lld graphs, %lld tested, %lld with no row, %lld not linked", k, all[k], tested[k], none[k], split[k]); if (both) printf(", %lld not linked with one end held", split_held[k]); puts(""); }
    return 0; }
static int trap(bool vertex) { string line; long long graphs = 0, tried = 0, found = 0;
    while (getline(cin, line)) if (!line.empty()) { read_graph(line); graphs++;
        for (int a = 0; a < n; a++) for (int b : nb[a]) { tried++; int u = vertex ? b : a, v = vertex ? -1 : b; gone = vertex ? 1ULL << a : 0; len = vertex ? n - 1 : n;
            u64 door = 0; if (vertex) { for (int x : nb[a]) door |= 1ULL << x; } else door = 1ULL << v;
            rows.clear(); count_ = 0; cur[0] = u; go(1, 1ULL << u, false, u, v); if (!count_) continue;
            parent_.resize(count_); iota(parent_.begin(), parent_.end(), 0); vector<unsigned char> q(len), pos(n);
            for (long long r = 0; r < count_; r++) { const unsigned char* p = &rows[r * len]; int h = p[len - 1]; for (int i = 0; i < len; i++) pos[p[i]] = i;
                for (int w : nb[h]) { if (gone >> w & 1 || edge_gone(h, w, u, v)) continue; int i = pos[w]; if (i >= len - 2) continue;
                    for (int k = 0; k <= i; k++) q[k] = p[k]; for (int k = i + 1; k < len; k++) q[k] = p[len - 1 - (k - i - 1)];
                    int x = find(r), y = find(lookup(q.data())); if (x != y) parent_[x] = y; } }
            map<int, pair<long long, bool>> gs; for (long long r = 0; r < count_; r++) { auto& g = gs[find(r)]; g.first++; if (door >> rows[r * len + len - 1] & 1) g.second = true; }
            long long least = -1; int traps = 0; for (auto& g : gs) if (!g.second.second) { traps++; if (least < 0 || g.second.first < least) least = g.second.first; }
            if (traps) { found++; if (vertex) printf("trap: %s less the vertex %d, rows from %d", line.c_str(), a, u); else printf("trap: %s less the edge %d %d, rows from %d", line.c_str(), u, v, u);
                printf(": %lld rows in %zu groups, %d of them traps, the smallest of %lld rows\n", count_, gs.size(), traps, least); } } }
    printf("%lld graphs, %lld choices, %lld with a trap\n", graphs, tried, found); return 0; }
int main(int argc, char** argv) { string mode = argc > 1 ? argv[1] : "";
    if (mode == "census") return census(argc > 2 && string(argv[2]) == "both", argc > 3 ? atoi(argv[3]) : 4);
    if (mode == "trap") return trap(false);
    if (mode == "trap4") return trap(true);
    fprintf(stderr, "usage: backbite_regular census [two|both] [K] | trap | trap4   (graph6 on standard input)\n"); return 1; }
