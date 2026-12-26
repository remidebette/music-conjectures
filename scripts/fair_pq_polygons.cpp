// Order pq, the whole line in the generating set: a web made of polygons along a progression.
//
// G = Z_p x| Z_q, elements (a, k), n: (a, k) -> (a + r^k, k), c: (a, k) -> (a, k + 1). The edge
// a ~ a + r^k of Cay(Z_p; +-1, +-r, ..., +-r^(q-1)) has axis k. A web is a connected set of
// these edges that reaches every residue, with two or four edges at each residue, on different
// axes; its Euler circuit is a Hamiltonian cycle of Cay(G; n, c, ..., c^(q-1)), and with at
// most 2pq/(q + 1) edges it gives a fair traversal (scripts/fair_pq_web.py and the note).
//
// Since 1 + s + ... + s^(q-1) = 0 for s = r^j, the walk x, x + 1, x + 1 + s, ... closes after q
// steps, one on each axis: a polygon. In the coordinate z = (s - 1) x + 1 its corners are
// y + s^m, m = 0, ..., q - 1, and the two edges at the corner y + s^m have the axes of s^(m-1)
// and s^m. Take the L polygons y = i / t, 0 <= i < L. Seen in t z, polygon i has the corners
// i + t s^m, so the corners of rank m fill an interval of length L that starts at t s^m. Let
// g_0, ..., g_(q-1) be the gaps between these q starts around Z_p. Then:
//   every residue is on a polygon                    when L >= every gap,
//   on at most two                                   when L <= every sum of two gaps in a row,
//   the two with corners that are not neighbours     when no two starts in a row are t s^m and
//                                                    t s^(m+1) (so the four axes differ),
//   and the polygons hang together                   when two gaps a != b, d = gcd(a, b), have
//                                                    a + b - d <= L and every gap + d <= L
// (polygons i and i + g meet for a gap g < L and i < L - g; the steps a and b tie the i of one
// class modulo d, every other gap then ties the classes, and the gaps add up to p, a prime).
// The web has q L edges, so L <= 2p/(q + 1) keeps it inside the bound.
//
// The program looks for t and j with such an L, for each prime. Below CHECK it also builds the
// web and checks it from its definition (two or four edges at each residue, on different
// axes, connected), then follows the cycle of G element by element.
//
// Usage:   g++ -O2 -std=c++17 -o fair_pq_polygons scripts/fair_pq_polygons.cpp
//          ./fair_pq_polygons Q LO HI [CHECK]   primes p = 1 mod Q in [LO, HI); webs built and
//                                               checked for p < CHECK (default 100000)
//
// Results. Q = 5: such a web for 7,830,610 of the 7,830,658 primes p < 600,000,000 (HI =
// 600000000, CHECK = 0: two minutes); the 48 without are at most 1931, and the webs of
// fair_pq_web.py cover them. The note proves that one exists for every prime p >= 10^8, so
// for Q = 5 every p is covered. Below 100000 all 2,339 webs are built and checked. Q = 7: for
// every prime p with 84407 < p < 10,000,000 (258 primes without, at most 84407; the 2,724
// webs below 200000 built and checked); the proof starts far above what was run.

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <utility>
#include <vector>

using namespace std;
typedef long long ll;
typedef unsigned long long ull;

static ull power(ull b, ull e, ull m) {
    ull x = 1;
    b %= m;
    while (e) {
        if (e & 1) x = (unsigned __int128)x * b % m;
        b = (unsigned __int128)b * b % m;
        e >>= 1;
    }
    return x;
}

static ull times(ull a, ull b, ull m) { return (unsigned __int128)a * b % m; }

struct Choice {
    ll t = 0, length = 0;
    int j = 0;
};

// t, j and L that meet the four conditions and the bound, or t = 0.
static Choice find(ll p, int q, ull r) {
    Choice found;
    ll budget = 2 * p / (q + 1);
    vector<pair<ll, int>> start(q);
    vector<ll> gap(q);
    for (ll t = 1; t < p; t++)
        for (int j = 1; j <= (q - 1) / 2; j++) {
            ull s = power(r, j, p), x = t;
            for (int m = 0; m < q; m++) {
                start[m] = {(ll)x, m};
                x = times(x, s, p);
            }
            sort(start.begin(), start.end());
            bool apart = true;
            ll largest = 0;
            for (int i = 0; i < q && apart; i++) {
                int turn = (start[(i + 1) % q].second - start[i].second + q) % q;
                if (turn == 1 || turn == q - 1) apart = false;
                gap[i] = ((start[(i + 1) % q].first - start[i].first) % p + p) % p;
                largest = max(largest, gap[i]);
            }
            if (!apart) continue;
            ll length = budget;
            for (int i = 0; i < q; i++) length = min(length, gap[i] + gap[(i + 1) % q]);
            if (largest > length) continue;
            for (int a = 0; a < q; a++)
                for (int b = a + 1; b < q; b++) {
                    if (gap[a] == gap[b]) continue;
                    ll d = gcd(gap[a], gap[b]);
                    if (gap[a] + gap[b] - d <= length && largest + d <= length) {
                        found.t = t;
                        found.j = j;
                        found.length = length;
                        return found;
                    }
                }
        }
    return found;
}

static int root(vector<int>& parent, int x) {
    while (parent[x] != x) x = parent[x] = parent[parent[x]];
    return x;
}

// The web of the choice, checked from its definition; then the cycle of G of an Euler circuit,
// followed element by element. Returns its number of edges of n, or -1.
static ll build_and_check(int p, int q, ull r, const Choice& c) {
    vector<int> H(q);
    for (int k = 0; k < q; k++) H[k] = (int)power(r, k, p);
    ull s = H[c.j], inverse_t = power(c.t, p - 2, p), inverse_s1 = power(s - 1 + p, p - 2, p);
    vector<pair<int, int>> edges;  // (a, k) for a ~ a + H[k]
    for (ll i = 0; i < c.length; i++) {
        ull y = times(i, inverse_t, p);
        for (int m = 0; m < q; m++) {
            ull z = (y + power(s, m, p)) % p;
            edges.push_back({(int)times((z + p - 1) % p, inverse_s1, p), c.j * m % q});
        }
    }
    int count = (int)edges.size();
    vector<vector<pair<int, int>>> at(p);  // (other end, edge)
    vector<int> parent(p);
    iota(parent.begin(), parent.end(), 0);
    for (int i = 0; i < count; i++) {
        int a = edges[i].first, b = (a + H[edges[i].second]) % p;
        at[a].push_back({b, i});
        at[b].push_back({a, i});
        parent[root(parent, a)] = root(parent, b);
    }
    for (int a = 0; a < p; a++) {
        if (at[a].size() != 2 && at[a].size() != 4) return -1;
        if (root(parent, a) != root(parent, 0)) return -1;
        vector<char> used(q, 0);
        for (auto [b, i] : at[a]) {
            if (used[edges[i].second]) return -1;
            used[edges[i].second] = 1;
        }
    }
    vector<char> taken(count, 0);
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
    if ((int)circuit.size() != count + 1) return -1;
    vector<char> passed(p, 0);
    vector<pair<int, int>> cycle;
    for (int i = 0; i < count; i++) {
        int a = circuit[i + 1].first;
        int k_in = edges[circuit[i + 1].second].second;
        int k_out = edges[circuit[(i + 1) % count + 1].second].second;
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
    if ((ll)cycle.size() != (ll)p * q) return -1;
    vector<char> met((size_t)p * q, 0);
    ll of_n = 0;
    for (ll i = 0; i < (ll)p * q; i++) {
        auto [a, k] = cycle[i];
        auto [b, l] = cycle[(i + 1) % ((ll)p * q)];
        if (met[(size_t)a * q + k]) return -1;
        met[(size_t)a * q + k] = 1;
        if (k == l) {
            if ((a + H[k]) % p != b && (b + H[k]) % p != a) return -1;
            of_n++;
        } else if (a != b) {
            return -1;
        }
    }
    return of_n;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s Q LO HI [CHECK]\n", argv[0]);
        return 2;
    }
    int q = atoi(argv[1]);
    ll lo = atoll(argv[2]), hi = atoll(argv[3]), check = argc > 4 ? atoll(argv[4]) : 100000;
    vector<bool> composite(hi + 1, false);
    for (ll i = 2; i * i <= hi; i++)
        if (!composite[i])
            for (ll m = i * i; m <= hi; m += i) composite[m] = true;
    ll primes = 0, without = 0, last_without = 0, checked = 0;
    for (ll p = max(lo, (ll)2 * q + 1); p < hi; p++) {
        if (p % q != 1 || composite[p]) continue;
        ull r = 1;
        for (ull g = 2; r == 1; g++) r = power(g, (p - 1) / q, p);
        primes++;
        Choice c = find(p, q, r);
        if (c.t == 0) {
            without++;
            last_without = p;
            continue;
        }
        if (p < check) {
            ll of_n = build_and_check((int)p, q, r, c);
            if (of_n != q * c.length || of_n * (q + 1) > 2 * p * q) {
                printf("p = %lld, q = %d: the web or its cycle fails the check\n", p, q);
                return 1;
            }
            checked++;
        }
    }
    printf("q = %d, primes in [%lld, %lld): %lld, without a web of polygons along a progression: "
           "%lld (the last one %lld); %lld webs built, checked and their cycles followed\n",
           q, lo, hi, primes, without, last_without, checked);
    return 0;
}
