// Hamiltonian paths of a note or triad graph and the groups backbite moves make of them:
// the same count as scripts/backbite.py (see its header and notes/problems/arxiv-2610.05068.md),
// in C++ for the larger graphs. Enumeration, not proof.
//
// Build:  g++ -O2 -std=c++17 -o out/backbite_count scripts/backbite_count.cpp
// Use:    out/backbite_count notes 12 3 4 7     (note clock, then steps)
//         out/backbite_count triads 24 9 14     (note clock, major third, fifth)
//         out/backbite_count edges 4 0 1 1 2 2 3 3 0   (vertices, then the edges as pairs)
// Prints: vertices, paths (a path and its reverse counted once), groups, and how many moves the
// first path found needs at most to reach any other of its group.
//
// The search drops a partial path as soon as the vertices left are not all reachable from its
// head through vertices left (they could not be visited). Limit: memory, one string per path.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef unsigned long long u64;
static int n;
static vector<vector<int>> adj;
static vector<u64> mask;
static vector<string> paths;
static string cur;

static bool reachable(int head, u64 used) {
    u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1)), left = all & ~used, seen = 0, front = mask[head] & left;
    while (front) { seen |= front; u64 next = 0; for (u64 f = front; f; f &= f - 1) next |= mask[__builtin_ctzll(f)]; front = next & left & ~seen; }
    return seen == left;
}
static void extend(u64 used) {
    if ((int)cur.size() == n) { string r(cur.rbegin(), cur.rend()); if (cur < r) paths.push_back(cur); return; }
    int head = cur.back();
    if (!reachable(head, used)) return;
    for (int w : adj[head]) if (!(used >> w & 1)) { cur.push_back((char)w); extend(used | 1ULL << w); cur.pop_back(); }
}
static string normal(string p) { string r(p.rbegin(), p.rend()); return min(p, r); }
static void moves(const string& p, vector<string>& out) {
    out.clear();
    for (int side = 0; side < 2; side++) {
        string q = side ? string(p.rbegin(), p.rend()) : p;
        int u = q[n - 1];
        for (int v : adj[u]) {
            int i = (int)q.find((char)v);
            if (i < n - 2) { string r = q.substr(0, i + 1); for (int j = n - 1; j > i; j--) r.push_back(q[j]); out.push_back(normal(r)); }
        }
    }
}
int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "see the header\n"); return 2; }
    string kind = argv[1]; int m = atoi(argv[2]);
    auto link = [&](int a, int b) { if (a != b && find(adj[a].begin(), adj[a].end(), b) == adj[a].end()) { adj[a].push_back(b); adj[b].push_back(a); } };
    if (kind == "notes") { n = m; adj.assign(n, {}); for (int k = 3; k < argc; k++) for (int v = 0; v < n; v++) link(v, (v + atoi(argv[k])) % n); }
    else if (kind == "edges") { n = m; adj.assign(n, {}); for (int k = 3; k + 1 < argc; k += 2) link(atoi(argv[k]), atoi(argv[k + 1])); }
    else { n = 2 * m; adj.assign(n, {}); int third = atoi(argv[3]), fifth = atoi(argv[4]);
        for (int r = 0; r < m; r++) { link(r, m + r); link(r, m + (r + third) % m); link(r, m + ((r - (fifth - third)) % m + m) % m); } }
    if (n > 64) { fprintf(stderr, "at most 64 vertices\n"); return 2; }
    mask.assign(n, 0); for (int v = 0; v < n; v++) for (int w : adj[v]) mask[v] |= 1ULL << w;
    for (int s = 0; s < n; s++) { cur.assign(1, (char)s); extend(1ULL << s); }
    unordered_map<string, int> index; index.reserve(paths.size() * 2);
    for (size_t i = 0; i < paths.size(); i++) index[paths[i]] = (int)i;
    vector<int> parent(paths.size()); for (size_t i = 0; i < parent.size(); i++) parent[i] = (int)i;
    auto find_ = [&](int x) { while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; } return x; };
    vector<string> out;
    for (size_t i = 0; i < paths.size(); i++) { moves(paths[i], out); for (auto& r : out) { int a = find_((int)i), b = find_(index[r]); if (a != b) parent[a] = b; } }
    size_t groups = 0; for (size_t i = 0; i < parent.size(); i++) if (find_((int)i) == (int)i) groups++;
    int far = 0;
    if (!paths.empty()) { vector<int> dist(paths.size(), -1); queue<int> todo; dist[0] = 0; todo.push(0);
        while (!todo.empty()) { int i = todo.front(); todo.pop(); far = max(far, dist[i]); moves(paths[i], out); for (auto& r : out) { int j = index[r]; if (dist[j] < 0) { dist[j] = dist[i] + 1; todo.push(j); } } } }
    printf("%s", kind.c_str()); for (int k = 2; k < argc; k++) printf(" %s", argv[k]);
    printf(": %d vertices, %zu paths, %zu group(s), at most %d moves from the first path\n", n, paths.size(), groups, far);
    return 0;
}
