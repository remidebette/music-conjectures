// Rows (Hamiltonian paths) of a note graph with two steps, or of the triads under three moves, and the groups backbites
// make of them, up to the symmetries of the graph: far fewer paths to keep than scripts/backbite_count.cpp.
// Enumeration, not proof. Notes and moves: notes/problems/arxiv-2610.05068.md.
//
// Build:  g++ -O2 -std=c++17 -o out/backbite_steps scripts/backbite_steps.cpp
// Use:    out/backbite_steps notes 24 1 5 [most paths]      note clock of 24, steps 1 and 5
//         out/backbite_steps triads 24 1 2 21 [most paths]  the triad (x, up) is joined to (r - x, down) for the three r
//         out/backbite_steps list notes 24                  the pairs of steps, up to multiplying the note clock by a unit
//         out/backbite_steps list triads 24                 the triples of r, up to units and translations
// The symmetries kept are x -> x + t and x -> t - x of the note clock (2n of them). Two rows are the same up to them, or
// read backwards, when their words of steps are. Linked: all words are joined by backbites, and the symmetries met going
// round closed chains of backbites are all of them.
// Prints: words, groups of words, whether all symmetries are met, whether every row has a crossing, words whose ends
// are joined, and the largest number of backbites to such a row.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef unsigned long long u64;
static int N, n, D;          // vertices, notes, neighbours
static int nb[64][4];        // nb[v][k]
static bool triads;
static int R[4];
static u64 mk[64];
static vector<u64> W;
static size_t cap = 60000000;
static int path_[64];

struct Sym { int s, t; };    // x -> s x + t on the notes
// The vertex 2x + d of the triads: note x, up (0) or down (1). A symmetry x -> x + t moves (x, up) to (x + t, up) and
// (x, down) to (x - t, down); x -> t - x exchanges up and down: (x, up) to (x - t, down), (x, down) to (x + t, up).
static int act(Sym g, int v) {
    if (!triads) return ((g.s * v + g.t) % n + n) % n;
    int x = v >> 1, d = v & 1;
    if (g.s > 0) return d ? 2 * (((x - g.t) % n + n) % n) + 1 : 2 * ((x + g.t) % n);
    return d ? 2 * ((x + g.t) % n) : 2 * (((x - g.t) % n + n) % n) + 1;
}
static vector<Sym> to0[64];  // symmetries that send v to 0
static u64 code(const int *p, Sym g) { // the word of g p, first vertex 0
    u64 w = 0; int a = act(g, p[0]);
    for (int i = 1; i < N; i++) {
        int b = act(g, p[i]), k = 0;
        while (nb[a][k] != b) k++;
        if (triads) { if (i == 1) w = k; else { int prev = 0; while (nb[a][prev] != act(g, p[i - 2])) prev++; w = w << 1 | (u64)((k - prev + 3) % 3 - 1); } }
        else w = w << 2 | k;
        a = b;
    }
    return w;
}
static void decode(u64 w, int *p) {
    p[0] = 0;
    if (!triads) { for (int i = 1; i < N; i++) p[i] = nb[p[i - 1]][w >> (2 * (N - 1 - i)) & 3]; return; }
    int k = (int)(w >> (N - 2)); p[1] = nb[0][k];
    for (int i = 2; i < N; i++) { k = (k + 1 + (int)(w >> (N - 1 - i) & 1)) % 3; p[i] = nb[p[i - 1]][k]; }
}
static u64 canon(const int *p, vector<Sym> *g) { // least word over symmetries and the two directions; g: all symmetries that give it
    int q[64]; reverse_copy(p, p + N, q); u64 best = ~0ULL; if (g) g->clear();
    for (const int *z : {p, (const int *)q}) for (Sym s : to0[z[0]]) { u64 c = code(z, s); if (c < best) { best = c; if (g) g->clear(); } if (g && c == best) g->push_back(s); }
    return best;
}
static bool reach(int h, u64 used) { u64 left = ((N == 64) ? ~0ULL : (1ULL << N) - 1) & ~used, seen = 0, f = mk[h] & left; while (f) { seen |= f; u64 g = 0, x = f; while (x) { int v = __builtin_ctzll(x); x &= x - 1; g |= mk[v]; } f = g & left & ~seen; } return seen == left; }
static bool over = false;
static void go(int l, u64 used) {
    if (over) return;
    if (l == N) { u64 c = canon(path_, nullptr); if (code(path_, {1, 0}) == c) { W.push_back(c); if (W.size() > cap) over = true; } return; }
    int h = path_[l - 1]; if (!reach(h, used)) return;
    { // at most one vertex left may have a single way through
        u64 left = ((1ULL << N) - 1) & ~used, x = left; int one = 0; while (x) { int v = __builtin_ctzll(x); x &= x - 1; int d = __builtin_popcountll(mk[v] & (left | 1ULL << h)); if (d < 2 && ++one > 1) return; } }
    for (int k = 0; k < D; k++) { int v = nb[h][k]; if (!(used >> v & 1)) { path_[l] = v; go(l + 1, used | 1ULL << v); } }
}
static Sym mul(Sym a, Sym b) { return {a.s * b.s, ((a.s * b.t + a.t) % n + n) % n}; }
static Sym inv(Sym a) { return {a.s, ((-a.s * a.t) % n + n) % n}; }
static int run() {
    D = triads ? 3 : (2 * R[1] % n == 0 || 2 * R[0] % n == 0) ? 3 : 4; N = triads ? 2 * n : n;
    for (int v = 0; v < N; v++) { if (triads) { int x = v >> 1; for (int k = 0; k < 3; k++) nb[v][k] = 2 * (((R[k] - x) % n + n) % n) + (1 - (v & 1)); }
        else { set<int> s; int k = 0; for (int q : {R[0], n - R[0], R[1], n - R[1]}) { int w = (v + q) % n; if (s.insert(w).second) nb[v][k++] = w; } D = k; }
        mk[v] = 0; for (int k = 0; k < D; k++) mk[v] |= 1ULL << nb[v][k]; }
    for (int v = 0; v < N; v++) for (int s : {1, -1}) for (int t = 0; t < n; t++) if (act({s, t}, v) == 0) to0[v].push_back({s, t});
    path_[0] = 0; go(1, 1);
    if (over) { printf("too many\n"); return 1; }
    sort(W.begin(), W.end()); size_t m = W.size();
    if (!m) { printf("no row\n"); return 0; }
    vector<unsigned char> dist(m, 255); vector<char> gs(m, 0); vector<signed char> gt(m, 0); vector<char> seen(m, 0);
    int groups = 0; bool cross = true, allsym = true; size_t closed = 0; vector<unsigned> st; vector<Sym> G;
    int g_ = n, refl = -1; vector<unsigned> fr;
    auto id = [&](u64 c) { return (unsigned)(lower_bound(W.begin(), W.end(), c) - W.begin()); };
    auto loop = [&](Sym s) { if (s.s > 0) g_ = gcd(g_, s.t); else if (refl < 0) refl = s.t; else g_ = gcd(g_, abs(s.t - refl)); };
    for (size_t r = 0; r < m; r++) if (!seen[r]) {
        groups++; g_ = n; refl = -1; seen[r] = 1; gs[r] = 1; gt[r] = 0; st.assign(1, (unsigned)r);
        while (!st.empty()) {
            unsigned x = st.back(); st.pop_back(); int p[64], q[64]; decode(W[x], p); Sym gx{gs[x], gt[x]};
            // the row g_x p is linked to the first word of the group
            canon(p, &G); for (Sym s : G) loop(mul(gx, mul(inv(s), inv(gx))));
            bool cr = false; for (int i = 0; i + 1 < N; i++) if ((mk[p[0]] >> p[i + 1] & 1) && (mk[p[N - 1]] >> p[i] & 1)) cr = true;
            cross &= cr; if (mk[p[0]] >> p[N - 1] & 1) { closed++; dist[x] = 0; fr.push_back(x); }
            for (int d = 0; d < 2; d++) { if (d) reverse(p, p + N); for (int j = 2; j < N; j++) if (mk[p[0]] >> p[j] & 1) {
                memcpy(q, p, sizeof q); reverse(q, q + j); u64 c = canon(q, &G); unsigned y = id(c);
                // s q = word y, so q = s^-1 w_y and g_x q = (g_x s^-1) w_y
                Sym h = mul(gx, inv(G[0]));
                if (!seen[y]) { seen[y] = 1; gs[y] = (char)h.s; gt[y] = (signed char)h.t; st.push_back(y); } else loop(mul(h, inv(Sym{gs[y], gt[y]}))); } }
        }
        if (refl < 0 || g_ != 1) allsym = false;
    }
    int far = 0; for (int d = 0; !fr.empty(); d++) { far = d; vector<unsigned> nx; for (unsigned x : fr) { int p[64], q[64]; decode(W[x], p); for (int e = 0; e < 2; e++) { if (e) reverse(p, p + N); for (int j = 2; j < N; j++) if (mk[p[0]] >> p[j] & 1) { memcpy(q, p, sizeof q); reverse(q, q + j); unsigned y = id(canon(q, nullptr)); if (dist[y] == 255) { dist[y] = (unsigned char)(d + 1); nx.push_back(y); } } } } fr.swap(nx); }
    bool nocyc = closed == 0, unreach = false; for (auto d : dist) if (d == 255) unreach = true;
    printf("words %zu groups %d symmetries %s crossing %s joined %zu far %s%d  %s\n", m, groups, allsym ? "all" : "NOT ALL", cross ? "yes" : "no", closed, nocyc ? "no cycle " : unreach ? "UNREACHED " : "", far, groups == 1 && allsym ? "LINKED" : "** NOT LINKED **");
    return 0;
}
int main(int ac, char **av) {
    string a = av[1];
    if (a == "list") { triads = string(av[2]) == "triads"; n = atoi(av[3]); set<vector<int>> done;
        if (!triads) for (int x = 1; x <= n / 2; x++) for (int y = x + 1; y <= n / 2; y++) { if (gcd(gcd(x, y), n) != 1) continue; vector<int> best;
            for (int u = 1; u < n; u++) if (gcd(u, n) == 1) { int p = x * u % n, q = y * u % n; p = min(p, n - p); q = min(q, n - q); vector<int> v{min(p, q), max(p, q)}; if (best.empty() || v < best) best = v; }
            if (done.insert(best).second) printf("notes %d %d %d\n", n, best[0], best[1]); }
        else for (int x = 1; x < n; x++) for (int y = x + 1; y < n; y++) { if (gcd(gcd(x, y), n) != 1) continue; vector<int> best; int r[3] = {0, x, y};
            for (int u = 1; u < n; u++) if (gcd(u, n) == 1) for (int k = 0; k < 3; k++) { vector<int> v; for (int z : r) v.push_back(((z - r[k]) * u % n + n) % n); sort(v.begin(), v.end()); if (best.empty() || v < best) best = v; }
            if (done.insert(best).second) printf("triads %d %d %d %d\n", n, best[0], best[1], best[2]); }
        return 0; }
    triads = a == "triads"; n = atoi(av[2]); int k = triads ? 3 : 2; for (int i = 0; i < k; i++) R[i] = atoi(av[3 + i]); if (ac > 3 + k) cap = atoll(av[3 + k]);
    printf("%s %d:", av[1], n); for (int i = 0; i < k; i++) printf(" %d", R[i]); printf("  "); return run();
}
