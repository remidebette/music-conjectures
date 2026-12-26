// Tours through the orbits of multiplication by r: the whole line of Z_p x| Z_q at once.
//
// The elements are (a, k), a in Z/p, k in Z/q, with c: (a, k) -> (a, k + 1) and
// n: (a, k) -> (a + r^k, k), r of order q modulo p (the problem's note,
// notes/problems/gillibert-fair-traversal.md). Multiplying on the left by c is a symmetry of
// every Cayley graph of the group, and its orbits are named by x = a r^-k in Z/p. On these
// names n is x -> x + 1 and c^j is x -> r^-j x. So when the generating set holds n and every
// power of c, the graph of the names is the cycle x ~ x + 1 of Z/p with every orbit
// {x, rx, r^2 x, ...} of multiplication by r made complete; 0 is an orbit by itself.
//
// An orbit tour is a Hamiltonian cycle of that graph that goes through each orbit in one
// visit: 0, then 1, then for each orbit an entry e and another element f of it as exit, the
// next entry being f + 1 or f - 1, the last exit being -1. It has (p - 1)/q + 1 steps +-1.
// Going from the element r^i g of an orbit to r^j g moves the level by i - j, whatever the way
// through the orbit, so the tour has a total level shift: the sum of (index of entry) - (index
// of exit) over the orbits. When it is not 0 modulo q, the tour repeated q times, read in the
// group, is a Hamiltonian cycle of Cay(G; n, c, ..., c^(q-1)) with p - 1 + q edges of n (the
// Factor Group Lemma for the symmetry c; the note has the reference). It depends on p and q
// only: the subgroup of order q has no other choice of orbits.
//
// With n and c alone the graph of the names is x ~ x + 1 and x ~ rx on Z/p: the orbits are
// cycles of length q. A pair tour is a Hamiltonian cycle of it with at most (p - 1)/2 steps +-1
// (an orbit may be visited several times) and a level shift that is not 0 modulo q, the step
// x -> rx moving the level by -1 and x -> x/r by +1. Repeated q times it is a Hamiltonian cycle
// of Cay(G; n, c) with at most q(p - 1)/2 edges of n, the half share.
//
// Usage:  g++ -O2 -std=c++17 -o fair_pq_orbits scripts/fair_pq_orbits.cpp
//         ./fair_pq_orbits line Q LO HI [STEPS]
//             for every prime p = 1 mod Q with LO <= p < HI: look for an orbit tour with a
//             nonzero level shift by extending a path of orbits at its end and, when no new
//             orbit is next to it, by a rotation (join the end to an orbit of the path and
//             turn the part after it round; L. Posa, Hamiltonian circuits in random graphs,
//             Discrete Math. 14 (1976) 359-364). At most STEPS (40000000) steps.
//         ./fair_pq_orbits pair Q LO HI [TRIES]
//             for every such prime and every r of order Q, one of r and 1/r: look for a pair
//             tour. For p < 40 every Hamiltonian cycle through 0 is tried in turn; above, a
//             path of residues is extended and rotated in the same way, steps inside an orbit
//             being preferred, TRIES (200) times at most.
// Each tour found is checked from the definition (line: every orbit once, entry and exit
// different, steps +-1 between orbits), then lifted: the walk it gives in the group (line: an
// orbit being walked from its entry to its exit through its other elements in turn) is
// followed for its pq steps and must pass every element once and close up, with the number of
// edges of n said above.
//
// What it shows (nothing is proved by it).
//   line: a tour for every prime p < 20000, for Q = 5, 7, 11, 13, 17, 19 and 23 (563, 377,
//   224, 187, 144, 120 and 98 primes), the longest search taking 38269 steps.
//   pair: a tour for every prime p < 5000 and every r, for Q = 5, 7, 11, 13, 17, 19 and 23
//   (326, 330, 330, 318, 336, 315 and 352 pairs (p, r)).

#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>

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

// The tour as lists: the orbit at each place, its entry and its exit.
struct Tour {
    std::vector<int> orbit, entry, exit_;
};

// Follows the tour in the group, q times round, and says whether it is a Hamiltonian cycle
// with p - 1 + q edges of n.
static bool lift_is_hamiltonian(int p, int q, int r, const std::vector<int>& index,
                                const std::vector<std::vector<int>>& members, const Tour& t) {
    std::vector<ll> pw(q);
    for (int k = 0; k < q; k++) pw[k] = power(r, k, p);
    std::vector<char> seen((size_t)p * q, 0);
    ll a = 0;
    int k = 0;
    ll count = 0, edges_n = 0;
    auto visit = [&]() {
        size_t g = (size_t)a * q + k;
        if (seen[g]) return false;
        seen[g] = 1;
        count++;
        return true;
    };
    auto name = [&]() { return (int)(a * pw[(q - k) % q] % p); };
    size_t places = t.orbit.size();
    for (int round = 0; round < q; round++) {
        if (name() != 0 || !visit()) return false;
        a = (a + pw[k]) % p;  // 0 -> 1
        edges_n++;
        for (size_t i = 0; i < places; i++) {
            int e = t.entry[i], f = t.exit_[i];
            if (name() != e || !visit()) return false;
            int at = index[e];
            const std::vector<int>& mem = members[t.orbit[i]];
            for (int j = 0; j < q; j++) {  // the other elements, the exit last
                int x = mem[j];
                if (x == e || x == f) continue;
                k = ((k + at - j) % q + q) % q;
                at = j;
                if (name() != x || !visit()) return false;
            }
            k = ((k + at - index[f]) % q + q) % q;
            if (name() != f || !visit()) return false;
            int next = i + 1 < places ? t.entry[i + 1] : 0;
            int d = ((next - f) % p + p) % p;
            if (d == 1) a = (a + pw[k]) % p;
            else if (d == p - 1) a = (a - pw[k] + p) % p;
            else return false;
            edges_n++;
        }
    }
    return a == 0 && k == 0 && count == (ll)p * q && edges_n == (ll)p - 1 + q;
}

// Follows a pair tour (the residues in the order of the tour, 0 first) in the group, q times
// round, and says whether it is a Hamiltonian cycle with q times `additive` edges of n.
static bool pair_lift_is_hamiltonian(int p, int q, int r, const std::vector<int>& tour,
                                     ll additive) {
    std::vector<ll> pw(q);
    for (int k = 0; k < q; k++) pw[k] = power(r, k, p);
    std::vector<char> seen((size_t)p * q, 0);
    ll a = 0, count = 0, edges_n = 0;
    int k = 0;
    for (int round = 0; round < q; round++) {
        for (int i = 0; i < p; i++) {
            int x = tour[i], y = tour[(i + 1) % p];
            if ((int)(a * pw[(q - k) % q] % p) != x) return false;
            size_t g = (size_t)a * q + k;
            if (seen[g]) return false;
            seen[g] = 1;
            count++;
            int d = ((y - x) % p + p) % p;
            if ((ll)x * r % p == y) k = (k + q - 1) % q;
            else if ((ll)y * r % p == x) k = (k + 1) % q;
            else if (d == 1) { a = (a + pw[k]) % p; edges_n++; }
            else if (d == p - 1) { a = (a - pw[k] + p) % p; edges_n++; }
            else return false;
        }
    }
    return a == 0 && k == 0 && count == (ll)p * q && edges_n == (ll)q * additive;
}

// The number of steps +-1 of a closed tour of the residues, or -1 when its level shift is 0
// modulo q. When y is both x + 1 and rx the graph has two edges from x to y, and the tour
// takes the one inside the orbit.
static ll pair_additive(int p, int q, int r, const std::vector<int>& tour) {
    ll additive = 0;
    int shift = 0;
    for (int i = 0; i < p; i++) {
        int x = tour[i], y = tour[(i + 1) % p];
        if ((ll)x * r % p == y) shift = (shift + q - 1) % q;
        else if ((ll)y * r % p == x) shift = (shift + 1) % q;
        else additive++;
    }
    return shift == 0 ? -1 : additive;
}

// Every Hamiltonian cycle through 0 in turn (small p): true when one is a pair tour.
static bool pair_search_all(int p, int q, int r, int ri, std::vector<int>& tour,
                            std::vector<char>& used) {
    int v = tour.back();
    int next[4] = {(v + 1) % p, (v + p - 1) % p, (int)((ll)v * r % p), (int)((ll)v * ri % p)};
    if ((int)tour.size() == p) {
        if (v != 1 && v != p - 1) return false;
        ll additive = pair_additive(p, q, r, tour);
        return additive >= 0 && additive <= (p - 1) / 2;
    }
    for (int u : next) {
        if (used[u]) continue;
        used[u] = 1;
        tour.push_back(u);
        if (pair_search_all(p, q, r, ri, tour, used)) return true;
        tour.pop_back();
        used[u] = 0;
    }
    return false;
}

static int pair_mode(int q, int lo, int hi, int tries) {
    std::mt19937 rng(3);
    int total = 0, found_count = 0;
    for (int p = lo; p < hi; p++) {
        if ((p - 1) % q != 0 || !is_prime(p)) continue;
        for (int r = 2; r < p; r++) {
            if (power(r, q, p) != 1) continue;
            int ri = (int)power(r, p - 2, p);
            if (ri < r) continue;
            total++;
            std::vector<int> tour;
            bool found = false;
            if (p < 40) {
                std::vector<char> used(p, 0);
                tour.assign(1, 0);
                used[0] = 1;
                found = pair_search_all(p, q, r, ri, tour, used);
            }
            for (int attempt = 0; attempt < tries && !found && p >= 40; attempt++) {
                std::vector<int> place(p, -1);
                tour.assign(1, 0);
                place[0] = 0;
                bool closed = false;
                for (ll steps = 0; steps < 200LL * p + 100000; steps++) {
                    int k = (int)tour.size(), v = tour[k - 1];
                    int next[4] = {(v + 1) % p, (v + p - 1) % p, (int)((ll)v * r % p),
                                   (int)((ll)v * ri % p)};
                    if (k == p && (v == 1 || v == p - 1) && tour[1] != v) {
                        closed = true;
                        break;
                    }
                    std::vector<int> extend, rotate;
                    for (int u : next) {
                        if (u == v) continue;
                        if (place[u] < 0) extend.push_back(u);
                        else if (place[u] < k - 2) rotate.push_back(u);
                    }
                    if (!extend.empty()) {
                        int u = extend[rng() % extend.size()];
                        for (int t = 2; t < 4; t++)
                            if (place[next[t]] < 0 && next[t] != v && rng() % 4) u = next[t];
                        place[u] = k;
                        tour.push_back(u);
                        continue;
                    }
                    if (rotate.empty()) break;
                    int i = place[rotate[rng() % rotate.size()]];
                    std::reverse(tour.begin() + i + 1, tour.end());
                    for (int j = i + 1; j < k; j++) place[tour[j]] = j;
                }
                if (!closed) continue;
                ll additive = pair_additive(p, q, r, tour);
                found = additive >= 0 && additive <= (p - 1) / 2;
            }
            if (found) {
                if (!pair_lift_is_hamiltonian(p, q, r, tour, pair_additive(p, q, r, tour))) {
                    std::printf("p = %d, r = %d: the lifted tour is not a Hamiltonian cycle\n",
                                p, r);
                    return 1;
                }
                found_count++;
            } else {
                std::printf("p = %d, q = %d, r = %d: no pair tour found\n", p, q, r);
            }
            std::fflush(stdout);
        }
    }
    std::printf("q = %d, %d <= p < %d: a pair tour, lifted and checked, for %d of %d pairs "
                "(p, r)\n", q, lo, hi, found_count, total);
    return 0;
}

int main(int argc, char** argv) {
    std::string mode = argc > 1 ? argv[1] : "";
    if (argc < 5 || (mode != "line" && mode != "pair")) {
        std::fprintf(stderr, "usage: fair_pq_orbits line Q LO HI [STEPS]\n"
                             "       fair_pq_orbits pair Q LO HI [TRIES]\n");
        return 2;
    }
    int q = std::atoi(argv[2]), lo = std::atoi(argv[3]), hi = std::atoi(argv[4]);
    if (mode == "pair") return pair_mode(q, lo, hi, argc > 5 ? std::atoi(argv[5]) : 200);
    ll max_steps = argc > 5 ? std::atoll(argv[5]) : 40000000LL;
    std::mt19937 rng(7);
    int total = 0, found_count = 0;
    ll longest = 0;
    for (int p = lo; p < hi; p++) {
        if ((p - 1) % q != 0 || !is_prime(p)) continue;
        int r = 0;
        for (int g = 2; g < p && !r; g++) {
            ll t = power(g, (p - 1) / q, p);
            if (t != 1) r = (int)t;
        }
        int m = (p - 1) / q;
        // orbit_of[x] from 1 to m (0 for x = 0); index[x] = i when x = r^i times the first
        // element found in its orbit.
        std::vector<int> orbit_of(p, 0), index(p, 0);
        std::vector<std::vector<int>> members(m + 1);
        int orbits = 0;
        for (int x = 1; x < p; x++) {
            if (orbit_of[x]) continue;
            orbits++;
            ll y = x;
            for (int i = 0; i < q; i++) {
                orbit_of[y] = orbits;
                index[y] = i;
                members[orbits].push_back((int)y);
                y = y * r % p;
            }
        }
        total++;
        Tour t;
        std::vector<int> place(m + 1, -1);
        auto restart = [&]() {
            for (int o : t.orbit) place[o] = -1;
            t.orbit.assign(1, orbit_of[1]);
            t.entry.assign(1, 1);
            t.exit_.assign(1, -1);
            place[orbit_of[1]] = 0;
        };
        restart();
        int last_orbit = orbit_of[p - 1];
        bool found = false;
        ll steps = 0;
        while (steps < max_steps && !found) {
            steps++;
            int k = (int)t.orbit.size();
            int here = t.orbit[k - 1], e = t.entry[k - 1];
            if (k == m && here == last_orbit && e != p - 1) {
                t.exit_[k - 1] = p - 1;
                int shift = 0;
                std::vector<char> once(m + 1, 0);
                bool good = true;
                for (int i = 0; i < k; i++) {
                    shift = ((shift + index[t.entry[i]] - index[t.exit_[i]]) % q + q) % q;
                    if (orbit_of[t.entry[i]] != t.orbit[i] || orbit_of[t.exit_[i]] != t.orbit[i]
                        || t.entry[i] == t.exit_[i] || once[t.orbit[i]])
                        good = false;
                    once[t.orbit[i]] = 1;
                    if (i + 1 < k) {
                        int d = ((t.entry[i + 1] - t.exit_[i]) % p + p) % p;
                        if (d != 1 && d != p - 1) good = false;
                    }
                }
                if (!good) {
                    std::printf("p = %d: a tour failed its check\n", p);
                    return 1;
                }
                if (shift != 0) {
                    if (!lift_is_hamiltonian(p, q, r, index, members, t)) {
                        std::printf("p = %d: the lifted tour is not a Hamiltonian cycle\n", p);
                        return 1;
                    }
                    found = true;
                    break;
                }
                t.exit_[k - 1] = -1;
            }
            // Steps from the end orbit: to a new orbit (extend) or to one of the path (rotate).
            // The elements 1 and -1 are kept for the two steps at 0.
            std::vector<std::array<int, 2>> extend, rotate;
            for (int f : members[here]) {
                if (f == e || f == p - 1 || f == 1) continue;
                for (int s : {1, p - 1}) {
                    int y = (f + s) % p;
                    if (y == 0 || y == p - 1 || y == 1) continue;
                    int o = orbit_of[y];
                    if (o == here) continue;
                    if (place[o] < 0) {
                        if (o == last_orbit && k < m - 1) continue;
                        extend.push_back({f, y});
                    } else {
                        int i = place[o];
                        if (i >= k - 2 || y == t.entry[i]) continue;
                        rotate.push_back({f, y});
                    }
                }
            }
            if (!extend.empty() && (rotate.empty() || rng() % 8)) {
                auto o = extend[rng() % extend.size()];
                t.exit_[k - 1] = o[0];
                place[orbit_of[o[1]]] = k;
                t.orbit.push_back(orbit_of[o[1]]);
                t.entry.push_back(o[1]);
                t.exit_.push_back(-1);
                continue;
            }
            if (rotate.empty()) {
                restart();
                continue;
            }
            auto o = rotate[rng() % rotate.size()];
            int i = place[orbit_of[o[1]]];
            // The path becomes places 0 .. i, then k - 1 down to i + 1, read backwards.
            t.exit_[i] = o[1];
            t.exit_[k - 1] = o[0];
            std::reverse(t.orbit.begin() + i + 1, t.orbit.end());
            std::reverse(t.entry.begin() + i + 1, t.entry.end());
            std::reverse(t.exit_.begin() + i + 1, t.exit_.end());
            for (int j = i + 1; j < k; j++) {
                std::swap(t.entry[j], t.exit_[j]);
                place[t.orbit[j]] = j;
            }
            t.exit_[k - 1] = -1;
        }
        longest = std::max(longest, steps);
        if (found) found_count++;
        else std::printf("p = %d, q = %d: no tour found in %lld steps\n", p, q, steps);
        std::fflush(stdout);
    }
    std::printf("q = %d, %d <= p < %d: an orbit tour, lifted and checked, for %d of %d primes "
                "(longest search %lld steps)\n", q, lo, hi, found_count, total, longest);
    return 0;
}
