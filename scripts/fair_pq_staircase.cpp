// Order pq, the whole line in the generating set: how often one staircase cycle ties the pieces.
//
// The note ("A single explicit staircase cycle") starts from F_0: every second edge of axis 0
// and of axis s = r^k after 0, so that 0 has no edge and the other residues of Z_p two. On three
// other axes a, b, d (up to sign) the staircase K(m) goes from 0 by m pairs of steps +a, +b,
// then +d, then m pairs -b, -a, then -d back to 0. With F_0 it is a web inside the bound
// (scripts/fair_pq_web.py has the lemma) when its 4m + 2 residues are different, it meets every
// piece of F_0, and 4m + 1 <= (q - 1) p / (q + 1).
//
// The residues of K(m) are among those of K(m + 1), so for given axes there is a least m that
// meets every piece and a largest m that keeps the residues different, and the program only
// compares them. It tries k = 1, ..., (q - 1)/2 (the other pairs of axes are multiples of
// these), every ordered choice of three other axes, and the signs of b and d (changing all
// three signs is the symmetry x -> -x of F_0).
//
// Usage:   g++ -O2 -std=c++17 -o fair_pq_staircase scripts/fair_pq_staircase.cpp
//          ./fair_pq_staircase Q LO HI [list]   primes p = 1 mod Q in [LO, HI); with a fifth
//                                               argument, one line for each p
//
// Results. Q = 5 (48 choices for each p): a staircase for every prime p < 1600; none for
// p = 1601, 1721, 1901, 1951, 2161, 2531, 2861, 2971 (8 of the 63 primes from 1000 to 3000),
// for 20 of the 91 primes from 3000 to 6000, 19 of 112 from 6000 to 10000 and 62 of 257 from
// 10000 to 20000. Q = 7 (720 choices): none for p = 5419 and p = 18229 among the 377 primes
// below 20000. Q = 11 and 13: a staircase for every prime p < 20000 (224 and 187 primes), the
// least 4m + 1 growing from under 0.1 p below 1000 to about 0.2 p above 10000. So one
// staircase is not a construction for every p.

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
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

static vector<int> parent_of;

static int root(int x) {
    while (parent_of[x] != x) x = parent_of[x] = parent_of[parent_of[x]];
    return x;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s Q LO HI [list]\n", argv[0]);
        return 2;
    }
    int q = atoi(argv[1]), lo = atoi(argv[2]), hi = atoi(argv[3]);
    bool list = argc > 4;
    int primes = 0, without = 0;
    vector<double> shares;
    double sum_least = 0, worst_least = 0;
    for (int p = max(lo, 2 * q + 1); p < hi; p++) {
        if (p % q != 1 || !is_prime(p)) continue;
        int r = 0;
        for (int g = 2; g < p; g++) {
            int t = (int)power(g, (p - 1) / q, p);
            if (t != 1 && (r == 0 || t < r)) r = t;
        }
        vector<int> H(q);
        for (int k = 0; k < q; k++) H[k] = (int)power(r, k, p);
        int most = (int)(((ll)(q - 1) * p / (q + 1) - 1) / 4);
        ll choices = 0, good = 0;
        int least = 1 << 30;
        for (int k = 1; k <= (q - 1) / 2; k++) {
            ll s = H[k];
            parent_of.resize(p);
            iota(parent_of.begin(), parent_of.end(), 0);
            for (int j = 1; j < p; j += 2) {
                parent_of[root(j)] = root(j + 1);
                parent_of[root((int)(j * s % p))] = root((int)((j + 1) * s % p));
            }
            vector<int> piece(p), name(p, -1);
            int pieces = 0;
            for (int x = 0; x < p; x++) {
                int f = root(x);
                if (name[f] < 0) name[f] = pieces++;
                piece[x] = name[f];
            }
            vector<int> other;
            for (int j = 1; j < q; j++)
                if (j != k) other.push_back(H[j]);
            int n = (int)other.size(), stamp = 0;
            vector<int> met(p, 0), met_piece(pieces, 0);
            for (int ia = 0; ia < n; ia++)
                for (int ib = 0; ib < n; ib++)
                    for (int id = 0; id < n; id++) {
                        if (ia == ib || ia == id || ib == id) continue;
                        for (int signs = 0; signs < 4; signs++) {
                            int a = other[ia];
                            int b = (signs & 1) ? p - other[ib] : other[ib];
                            int d = (signs & 2) ? p - other[id] : other[id];
                            choices++;
                            stamp++;
                            int reached = 0, found = -1;
                            bool simple = true;
                            auto add = [&](int x) {
                                if (met[x] == stamp) {
                                    simple = false;
                                    return;
                                }
                                met[x] = stamp;
                                if (met_piece[piece[x]] != stamp) {
                                    met_piece[piece[x]] = stamp;
                                    reached++;
                                }
                            };
                            add(0);
                            add(d);
                            int x = 0;
                            for (int m = 1; m <= most && simple; m++) {
                                int y = (x + a) % p;
                                x = (y + b) % p;
                                add(y);
                                if (simple) add((y + d) % p);
                                if (simple) add(x);
                                if (simple) add((x + d) % p);
                                if (simple && reached == pieces) {
                                    found = m;
                                    break;
                                }
                            }
                            if (found > 0) {
                                good++;
                                least = min(least, found);
                            }
                        }
                    }
        }
        primes++;
        shares.push_back((double)good / choices);
        if (good == 0) {
            without++;
        } else {
            double share = (4.0 * least + 1) / p;
            sum_least += share;
            worst_least = max(worst_least, share);
        }
        if (list)
            printf("p = %d: %lld of %lld choices give a web; least 4m + 1 = %d\n", p, good,
                   choices, good ? 4 * least + 1 : -1);
    }
    if (primes == 0) return 0;
    sort(shares.begin(), shares.end());
    printf("q = %d, primes in [%d, %d): %d, no staircase for %d of them; share of the choices "
           "that give a web: least %.3f, median %.3f; least 4m + 1 over p: mean %.3f, "
           "largest %.3f (bound %.3f)\n",
           q, lo, hi, primes, without, shares[0], shares[primes / 2],
           sum_least / max(1, primes - without), worst_least, (q - 1.0) / (q + 1));
    return 0;
}
