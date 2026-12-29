// Order pq, the set {n, c}, every step forwards: is there a spanning tree of sites and cosets?
//
// The setting is that of scripts/fair_pq_directed.cpp and of the note
// (notes/problems/gillibert-fair-traversal.md, "When the count is reached: trees of sites and
// cosets"). The picture is this: the points are the residues modulo m (the cosets of <c>),
// and each residue x has a block {x, x + 1, x + 1 + r, ..., x + 1 + r + ... + r^(q-2)} (the
// cosets that one site meets), where r has order q modulo m and 1 + r + ... + r^(q-1) = 0. A
// set of (m - 1)/(q - 1) blocks that reaches every residue and is connected has no closed
// chain; it is a Hamiltonian cycle of Cay(Z_m x| Z_q; n, c) with the least possible number of
// edges of n. The modulus need not be prime here.
//
// The search is exact. Root the tree at the residue 0: every block then has one residue
// nearest to the root (its parent) and q - 1 children, and every residue but 0 is a child
// once. So the children of the blocks tile the residues other than 0, and the parents close
// no ring. The program picks the residue not yet reached with the fewest blocks left, tries
// each of them with each choice of parent, and goes back when a residue has none.
//
// Usage:   g++ -O2 -std=c++17 -o fair_pq_site_trees scripts/fair_pq_site_trees.cpp
//          ./fair_pq_site_trees Q M R [STEPS]   r = R of order Q modulo M; at most STEPS
//                                               steps of the search (default 4000000000)
//
// Results:
//   3 7 2, 3 13 3      7 and 91 trees (every one is listed when STEPS is not reached)
//   5 41 10            none (7,339 steps), as found before by trying every set
//   5 61 9             none (149,863 steps)
//   5 101 95           none (54,375,473 steps)
//   5 121 3 100000000  not decided
// A count that proves nothing says why: of the sets of (m - 1)/4 blocks for q = 5, about
// e^(0.56 m), a set of that many random sets of five residues is a tree with probability
// about e^(-0.60 m), so no tree is expected; for q = 3 the same count gives e^(0.24 m) trees.
// For q = 5 there are too few blocks, m of them, for a tree to be likely.

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>

static int m, q;
static std::vector<int> block;           // 0, 1, 1 + r, ..., 1 + r + ... + r^(q-2)
static std::vector<char> reached;
static std::vector<int> parent;          // parent residue of a residue reached, -1 at the top
static std::vector<std::pair<int, int>> chosen;
static long long steps = 0, max_steps, found = 0;

static int top(int u) {
    while (parent[u] != -1) u = parent[u];
    return u;
}

// The blocks through u that can still be put in, each with the index of its parent.
static void options(int u, std::vector<std::pair<int, int>>& out) {
    out.clear();
    for (int i = 0; i < q; i++) {
        int x = ((u - block[i]) % m + m) % m, in = 0, where = -1;
        for (int t = 0; t < q; t++)
            if (reached[(x + block[t]) % m]) { in++; where = t; }
        if (in > 1) continue;
        for (int j = 0; j < q; j++) {
            if (j == i || (in == 1 && where != j)) continue;
            int e = top((x + block[j]) % m);
            bool ring = false;
            for (int t = 0; t < q; t++)
                if (t != j && (x + block[t]) % m == e) ring = true;
            if (!ring) out.push_back({x, j});
        }
    }
}

static bool search(int left) {
    if (++steps > max_steps) return true;
    if (left == 0) {
        found++;
        std::vector<int> xs;
        for (auto& c : chosen) xs.push_back(c.first);
        std::sort(xs.begin(), xs.end());
        for (int x : xs) printf("%d ", x);
        printf("\n");
        return false;
    }
    std::vector<std::pair<int, int>> best, cur;
    size_t fewest = (size_t)-1;
    for (int u = 0; u < m; u++) {
        if (reached[u]) continue;
        options(u, cur);
        if (cur.size() < fewest) { fewest = cur.size(); best = cur; if (fewest <= 1) break; }
    }
    for (auto& c : best) {
        int x = c.first, j = c.second, p = (x + block[j]) % m;
        for (int t = 0; t < q; t++)
            if (t != j) { int v = (x + block[t]) % m; reached[v] = 1; parent[v] = p; }
        chosen.push_back(c);
        if (search(left - (q - 1))) return true;
        chosen.pop_back();
        for (int t = 0; t < q; t++)
            if (t != j) { int v = (x + block[t]) % m; reached[v] = 0; parent[v] = -1; }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage: fair_pq_site_trees Q M R [STEPS]\n"); return 2; }
    q = atoi(argv[1]); m = atoi(argv[2]);
    long long r = atoll(argv[3]) % m, x = 1, sum = 0;
    max_steps = argc > 4 ? atoll(argv[4]) : 4000000000LL;
    for (int k = 0; k < q; k++) { block.push_back((int)(sum % m)); sum += x; x = x * r % m; }
    if (x != 1 || sum % m != 0 || r == 1) {
        fprintf(stderr, "R must have order Q modulo M, with 1 + R + ... + R^(Q-1) = 0\n");
        return 2;
    }
    reached.assign(m, 0); parent.assign(m, -1); reached[0] = 1;
    if ((m - 1) % (q - 1) == 0) search(m - 1);
    printf("q = %d, m = %d, r = %lld: %lld trees, %lld steps%s\n", q, m, r, found, steps,
           steps > max_steps ? " (stopped: not decided)" : "");
    return 0;
}
