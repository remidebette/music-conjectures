// Order pq, the whole line in the generating set: a web that is connected from the start.
//
// G = Z_p x| Z_q, elements (a, k), n: (a, k) -> (a + r^k, k), c: (a, k) -> (a, k + 1). The edge
// a ~ a + r^k of Cay(Z_p; +-1, +-r, ..., +-r^(q-1)) has axis k and stands for the edge of n
// from (a, k) to (a + r^k, k). A web is a connected set of these edges that reaches every
// residue, with an even number of edges at each residue and no two of them on one axis; its
// Euler circuit is a Hamiltonian cycle of Cay(G; n, c, ..., c^(q-1)) (scripts/fair_pq_web.py
// and the note have the lemma).
//
// Here the web is every second edge of axis 0 after 0, together with a spanning tree on the
// axes 1, ..., q - 1 in which 0 has two edges and every other residue one or three, the edges
// at a residue on different axes. It has 3(p - 1)/2 edges, inside the bound 2pq/(q + 1).
//
// The tree grows by giving a leaf two new neighbours, the leaf and the neighbours taken where
// a residue not yet reached has the fewest neighbours not yet reached. When no leaf can grow
// and residues are left, the branch below a residue of the tree close to one of them is cut
// off and grown again, with other random choices. The tree found is checked from its
// definition, and the cycle of G is followed element by element.
//
// Usage:   g++ -O2 -std=c++17 -o fair_pq_tree scripts/fair_pq_tree.cpp
//          ./fair_pq_tree Q LO HI [ROUNDS]     primes p = 1 mod Q in [LO, HI); at most ROUNDS
//                                              branches cut for one p (default 2000000)
//
// Results: a tree for every prime p < 5000 with Q = 7, 11, 13, 17, 19, 23 (338 pairs, at most
// 20,225 branches cut for Q = 7 and 33 for Q = 23) and for every prime p < 3500 with Q = 5
// (120 primes). For Q = 5 the growth alone ends for five primes only, and the number of
// branches cut grows fast with p: at most 19,888 for p < 1500, 760,697 for p < 3000 and
// 1,850,519 for p = 3001, close to the default limit: each p takes minutes there, and the run
// was stopped at 3500. None of this is a proof for every p.

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <utility>
#include <vector>

using namespace std;
typedef long long ll;

static ll power(ll b, ll e, ll m) {
    ll x = 1;
    b %= m;
    while (e) {
        if (e & 1) x = x * b % m;
        b = b * b % m;
        e >>= 1;
    }
    return x;
}

static bool is_prime(int n) {
    if (n < 2) return false;
    for (int d = 2; (ll)d * d <= n; d++)
        if (n % d == 0) return false;
    return true;
}

struct Tree {
    int p, q;
    vector<int> H;
    vector<vector<pair<int, int>>> nbr;  // (neighbour, axis) on the axes 1 .. q - 1
    vector<int> parent, up_axis, unreached_nbrs;
    vector<vector<int>> children;
    vector<char> in_tree;
    vector<int> left, place;  // the residues not reached, and where each is in that list
    int unreached;
    mt19937 rng;

    Tree(int p_, int q_, int r, unsigned seed) : p(p_), q(q_), rng(seed) {
        H.resize(q);
        for (int k = 0; k < q; k++) H[k] = (int)power(r, k, p);
        nbr.assign(p, {});
        for (int x = 0; x < p; x++)
            for (int k = 1; k < q; k++) {
                nbr[x].push_back({(x + H[k]) % p, k});
                nbr[x].push_back({(x - H[k] + p) % p, k});
            }
        parent.assign(p, -1);
        up_axis.assign(p, -1);
        children.assign(p, {});
        in_tree.assign(p, 0);
        unreached_nbrs.assign(p, 2 * (q - 1));
        place.assign(p, -1);
        for (int x = 1; x < p; x++) {
            place[x] = (int)left.size();
            left.push_back(x);
        }
        in_tree[0] = 1;
        for (auto [y, k] : nbr[0]) unreached_nbrs[y]--;
        unreached = p - 1;
    }

    void reach(int y, int leaf, int k) {
        in_tree[y] = 1;
        unreached--;
        parent[y] = leaf;
        up_axis[y] = k;
        children[leaf].push_back(y);
        left[place[y]] = left.back();
        place[left.back()] = place[y];
        left.pop_back();
        place[y] = -1;
        for (auto [z, kk] : nbr[y]) unreached_nbrs[z]--;
    }

    void unreach(int x) {
        children[x].clear();
        in_tree[x] = 0;
        parent[x] = up_axis[x] = -1;
        unreached++;
        place[x] = (int)left.size();
        left.push_back(x);
        for (auto [z, k] : nbr[x]) unreached_nbrs[z]++;
    }

    double jitter() { return uniform_real_distribution<double>(0.0, 1.0)(rng); }

    // For a leaf: on each axis other than the one to its parent, the neighbour not yet
    // reached with the fewest neighbours not yet reached (-1 when there is none).
    void options(int leaf, vector<int>& best) {
        best.assign(q, -1);
        for (auto [y, k] : nbr[leaf]) {
            if (k == up_axis[leaf] || in_tree[y]) continue;
            if (best[k] < 0 || unreached_nbrs[y] < unreached_nbrs[best[k]]) best[k] = y;
        }
    }

    void grow(set<int>& leaves) {
        vector<int> best, chosen;
        while (true) {
            int leaf = -1;
            double score = 0;
            for (auto it = leaves.begin(); it != leaves.end();) {
                int l = *it;
                if (!in_tree[l] || !children[l].empty()) {
                    it = leaves.erase(it);
                    continue;
                }
                options(l, best);
                int axes = 0, least = 1 << 30;
                for (int k = 1; k < q; k++)
                    if (best[k] >= 0) {
                        axes++;
                        least = min(least, unreached_nbrs[best[k]]);
                    }
                if (axes == 0) {
                    it = leaves.erase(it);
                    continue;
                }
                if (axes >= 2) {
                    double s = least + jitter();
                    if (leaf < 0 || s < score) {
                        leaf = l;
                        score = s;
                    }
                }
                ++it;
            }
            if (leaf < 0) return;
            options(leaf, best);
            vector<pair<double, int>> order;
            for (int k = 1; k < q; k++)
                if (best[k] >= 0) order.push_back({unreached_nbrs[best[k]] + jitter(), k});
            sort(order.begin(), order.end());
            for (int i = 0; i < 2; i++) {
                int k = order[i].second, y = best[k];
                reach(y, leaf, k);
                leaves.insert(y);
                for (auto [z, kk] : nbr[y])
                    if (in_tree[z] && children[z].empty()) leaves.insert(z);
            }
        }
    }

    // Cut the branch below a residue of the tree near a residue not reached, and grow again.
    void cut_and_grow() {
        int y = left[rng() % left.size()];
        vector<int> near;
        for (auto [z, k] : nbr[y])
            if (in_tree[z] && z != 0) near.push_back(z);
        if (near.empty()) return;
        int a = near[rng() % near.size()];
        for (int up = rng() % 4; up > 0; up--)
            if (parent[a] > 0) a = parent[a];
        vector<int> stack(children[a]);
        children[a].clear();
        while (!stack.empty()) {
            int x = stack.back();
            stack.pop_back();
            for (int c : children[x]) stack.push_back(c);
            unreach(x);
        }
        set<int> leaves = {a};
        for (int u : left)
            for (auto [z, k] : nbr[u])
                if (in_tree[z] && children[z].empty()) leaves.insert(z);
        grow(leaves);
    }

    // The tree from its definition: spanning, 0 with two edges, the others one or three, the
    // edges at a residue on different axes among 1 .. q - 1.
    bool check_tree() {
        int count = 0;
        vector<int> stack = {0};
        vector<char> seen(p, 0);
        seen[0] = 1;
        while (!stack.empty()) {
            int x = stack.back();
            stack.pop_back();
            count++;
            int degree = (int)children[x].size() + (x != 0);
            if (x == 0 ? degree != 2 : (degree != 1 && degree != 3)) return false;
            vector<char> used(q, 0);
            if (x != 0) used[up_axis[x]] = 1;
            for (int c : children[x]) {
                int k = up_axis[c];
                if (k < 1 || k >= q || used[k] || seen[c] || parent[c] != x) return false;
                if ((x + H[k]) % p != c && (c + H[k]) % p != x) return false;
                used[k] = 1;
                seen[c] = 1;
                stack.push_back(c);
            }
        }
        return count == p;
    }

    // The cycle of G given by an Euler circuit of the web; returns its number of edges of n,
    // or -1 when it is not a Hamiltonian cycle of Cay(G; n, c, ..., c^(q-1)).
    int lift_and_check() {
        vector<pair<int, int>> edges;  // (a, k) for a ~ a + H[k]
        for (int i = 1; i < p; i += 2) edges.push_back({i, 0});
        for (int y = 1; y < p; y++) {
            int k = up_axis[y], x = parent[y];
            edges.push_back({(x + H[k]) % p == y ? x : y, k});
        }
        int m = (int)edges.size();
        vector<vector<pair<int, int>>> at(p);  // (other end, edge)
        for (int i = 0; i < m; i++) {
            int a = edges[i].first, b = (a + H[edges[i].second]) % p;
            at[a].push_back({b, i});
            at[b].push_back({a, i});
        }
        vector<char> taken(m, 0);
        vector<int> next(p, 0);
        vector<pair<int, int>> stack = {{0, -1}}, circuit;  // (residue, edge that reached it)
        while (!stack.empty()) {
            int a = stack.back().first;
            while (next[a] < (int)at[a].size() && taken[at[a][next[a]].second]) next[a]++;
            if (next[a] == (int)at[a].size()) {
                circuit.push_back(stack.back());
                stack.pop_back();
            } else {
                auto [b, i] = at[a][next[a]];
                taken[i] = 1;
                stack.push_back({b, i});
            }
        }
        reverse(circuit.begin(), circuit.end());
        if ((int)circuit.size() != m + 1) return -1;
        vector<char> passed(p, 0);
        vector<pair<int, int>> cycle;
        for (int i = 0; i < m; i++) {
            int a = circuit[i + 1].first;
            int k_in = edges[circuit[i + 1].second].second;
            int k_out = edges[circuit[(i + 1) % m + 1].second].second;
            if (k_in == k_out) return -1;
            cycle.push_back({a, k_in});
            if (!passed[a]) {
                passed[a] = 1;
                vector<char> with_edge(q, 0);
                for (auto [b, e] : at[a]) with_edge[edges[e].second] = 1;
                for (int k = 0; k < q; k++)
                    if (!with_edge[k]) cycle.push_back({a, k});
            }
            cycle.push_back({a, k_out});
        }
        if ((int)cycle.size() != p * q) return -1;
        vector<char> met((size_t)p * q, 0);
        int count = 0;
        for (int i = 0; i < p * q; i++) {
            auto [a, k] = cycle[i];
            auto [b, l] = cycle[(i + 1) % (p * q)];
            if (met[(size_t)a * q + k]) return -1;
            met[(size_t)a * q + k] = 1;
            if (k == l) {
                if ((a + H[k]) % p != b && (b + H[k]) % p != a) return -1;
                count++;
            } else if (a != b) {
                return -1;
            }
        }
        return count;
    }
};

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s Q LO HI [ROUNDS]\n", argv[0]);
        return 2;
    }
    int q = atoi(argv[1]), lo = atoi(argv[2]), hi = atoi(argv[3]);
    ll rounds = argc > 4 ? atoll(argv[4]) : 2000000;
    int total = 0, found = 0, at_once = 0;
    ll most = 0;
    for (int p = max(lo, 2 * q + 1); p < hi; p++) {
        if (p % q != 1 || !is_prime(p)) continue;
        int r = 0;
        for (int g = 2; g < p; g++) {
            int t = (int)power(g, (p - 1) / q, p);
            if (t != 1 && (r == 0 || t < r)) r = t;
        }
        total++;
        Tree tree(p, q, r, 1);
        set<int> leaves = {0};
        tree.grow(leaves);
        ll cuts = 0;
        while (tree.unreached > 0 && cuts < rounds) {
            tree.cut_and_grow();
            cuts++;
        }
        if (tree.unreached > 0) {
            printf("p = %d, q = %d: %d residues not reached after %lld branches cut\n", p, q,
                   tree.unreached, cuts);
            continue;
        }
        if (!tree.check_tree() || tree.lift_and_check() != 3 * (p - 1) / 2 ||
            (ll)3 * (p - 1) / 2 > (ll)2 * p * q / (q + 1)) {
            printf("p = %d, q = %d: the tree or its cycle fails the check\n", p, q);
            return 1;
        }
        found++;
        at_once += cuts == 0;
        most = max(most, cuts);
        fflush(stdout);
    }
    printf("q = %d, primes in [%d, %d): %d of %d with a tree, each checked and its cycle of "
           "3(p - 1)/2 edges of n followed; %d by growth alone, at most %lld branches cut\n",
           q, lo, hi, found, total, at_once, most);
    return 0;
}
