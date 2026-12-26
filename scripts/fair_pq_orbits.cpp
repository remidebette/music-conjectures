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
// Usage:  g++ -O2 -std=c++17 -o fair_pq_orbits scripts/fair_pq_orbits.cpp
//         ./fair_pq_orbits Q LO HI [STEPS]
//             for every prime p = 1 mod Q with LO <= p < HI: look for an orbit tour with a
//             nonzero level shift by extending a path of orbits at its end and, when no new
//             orbit is next to it, by a rotation (join the end to an orbit of the path and
//             turn the part after it round; L. Posa, Hamiltonian circuits in random graphs,
//             Discrete Math. 14 (1976) 359-364). At most STEPS (40000000) steps.
// Each tour found is checked from the definition (every orbit once, entry and exit different,
// steps +-1 between orbits), then lifted: the walk it gives in the group, an orbit being
// walked from its entry to its exit through its other elements in turn, is followed for its
// pq steps and must pass every element once and close up, with p - 1 + q edges of n.
//
// What it shows (nothing is proved by it): a tour for every prime p < 20000, for
// Q = 5, 7, 11, 13, 17, 19 and 23 (563, 377, 224, 187, 144, 120 and 98 primes), the longest
// search taking 38269 steps.

#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <random>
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

int main(int argc, char** argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: fair_pq_orbits Q LO HI [STEPS]\n");
        return 2;
    }
    int q = std::atoi(argv[1]), lo = std::atoi(argv[2]), hi = std::atoi(argv[3]);
    ll max_steps = argc > 4 ? std::atoll(argv[4]) : 40000000LL;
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
