// Directed Hamiltonian cycles of Cay(Z_p x| Z_q; n, c): straight sites and turn sites.
//
// The elements are (a, k), a in Z/p, k in Z/q, with c: (a, k) -> (a, k + 1) and
// n: (a, k) -> (a + r^k, k), r of order q modulo p (the problem's note,
// notes/problems/gillibert-fair-traversal.md). Here every step goes forwards: from g to gn or
// to gc. If g goes to gn then g n c^-1 cannot go to its gc, which is the same element, so it
// goes by n too: the choice is the same along each orbit of n c^-1 (R. A. Rankin, A
// campanological problem in group theory, Proc. Cambridge Philos. Soc. 44 (1948) 17-25, Lemma 1,
// pp. 18-19, there with multiplication on the other side). The orbit of (a, k) is named by its
// site z = a + r^(k+1)/(r - 1) in Z/p, and in the coordinates (z, k)
//   n is  z -> z + r^k                (straight on, in direction k),
//   c is  k -> k + 1, z -> z + r^k    (turn to the next direction, then one step).
// So a choice is a set U of straight sites, the other sites being turn sites, and it always
// gives a permutation of the elements. It has q|U| arcs of n. With no straight site the loops
// are the p cosets of <c>; with no turn site, the q cosets of <n>.
//
// Usage:  g++ -O2 -std=c++17 -o fair_pq_directed scripts/fair_pq_directed.cpp
//         ./fair_pq_directed least P Q UMAX
//             the least number of loops over all sets of u straight sites, u = 1 .. UMAX, by
//             trying every set that holds the site 0 (translations of the sites are symmetries)
//         ./fair_pq_directed tours Q LO HI [STARTS [MOVES]]
//             for every prime p = 1 mod Q with LO <= p < HI and every r of order Q, one of r,
//             1/r: the least u for which a search by trial finds one loop, from
//             u = (p - 1)/(Q - 1) upwards. STARTS (20) random sets of u sites, each changed by
//             MOVES (20000) exchanges of a straight site and a turn site, kept when the number
//             of loops does not grow.
//         ./fair_pq_directed runs Q LO HI
//             the same cases, with the straight sites in a run 0, d, 2d, ..., (u - 1)d along a
//             progression of sites: the first (u, d) that gives one loop, u going down from
//             the line allowance to the least number possible, then up to the pair allowance,
//             and d going up from 1 (d and -d give the same sets up to a translation). A step
//             d is passed over when some coset of <c> holds no straight site, which leaves
//             that coset as a loop of its own.
// Each loop count follows the permutation from the definition above, element by element.
//
// Two allowances are printed with it. A Hamiltonian cycle with q u arcs of n, less one of them,
// is a Hamiltonian path with q u - 1 edges of n. The fairness proof for every generating set on
// one line needs at most 2(pq - 1)/(q + 1) of them ("line"); for the set {n, c} alone it needs
// at most (pq - 1)/2 ("pair").
//
// What it shows (nothing is proved by it).
//   least 11 5 6:   7 5 3 1 1 1      least 31 5 9:  27 23 19 15 11 7 5 3 1
//   least 29 7 8:   23 17 13 9 5 3 1 1               least 23 11 6: 13 9 5 3 1 1
//   so one loop needs 4, 9, 7 and 5 straight sites, where the count below allows 3, 8, 5 and 3
//   (each straight site joins at most q loops, so there are at least p - (q - 1)u of them).
//   For p = 11, q = 5, r = 3 and for p = 23, q = 11, r = 2 the line allowance is 3: no
//   directed Hamiltonian cycle is within it.
//   tours 5 11 300, 7 29 300, 11 23 300, 13 53 300, 17 103 300: 125 cases; one loop found
//   within the pair allowance in all of them, and within the line allowance in 110. The 15
//   others have p small against q: p = 11 (q = 5), p = 43 for one r (q = 7), p = 23 (q = 11),
//   p = 53 for three r (q = 13), p = 103 and 137 for two r each (q = 17). Apart from the two
//   cases tried in full above, a miss of this search says nothing.
//   least 41 5 10 (some minutes): 37 33 29 25 21 17 13 9 5 3, and least 43 7 7:
//   37 31 25 19 13 9 5. Here (p - 1)/(q - 1) is a whole number, 10 and 7, and that many
//   straight sites do not give one loop: no spanning tree of sites and cosets (the note).
//   runs 5 11 100000, 7 11 60000, 11 11 20000, 13 11 20000 (a few minutes each): 4774, 3015,
//   1120 and 1122 cases. A run gives one loop within the pair allowance in all of them but
//   three (p = 11, q = 5, r = 5; p = 23, q = 11, both r), and within the line allowance in
//   4760, 2985, 989 and 896 of them: in every case with p > 241 (q = 5), p > 953 (q = 7),
//   p > 4093 (q = 11) and p > 11831 (q = 13). 41715, 33000, 138526 and 218103 runs followed.
//   runs 17 11 4000: 280 cases, all within the pair allowance, 11 within the line allowance.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <vector>

#include "fair_pq.h"
using namespace std;

static int p, q, r;
static vector<int> pw;       // pw[k] = r^k
static vector<int> site_of;  // site of the element a * q + k
static vector<int> by_n, by_c;
static vector<char> straight;
static vector<int> mark;
static int stamp = 0;

static void setup() {
    pw.assign(q, 1);
    for (int k = 1; k < q; k++) pw[k] = (long long)pw[k - 1] * r % p;
    long long lambda = r * power(r - 1, p - 2, p) % p;  // r/(r - 1)
    int nv = p * q;
    site_of.resize(nv), by_n.resize(nv), by_c.resize(nv), mark.assign(nv, 0);
    for (int a = 0; a < p; a++)
        for (int k = 0; k < q; k++) {
            int g = a * q + k;
            site_of[g] = (int)((a + lambda * pw[k]) % p);
            by_n[g] = ((a + pw[k]) % p) * q + k;
            by_c[g] = a * q + (k + 1) % q;
        }
    straight.assign(p, 0);
}

static int loops() {
    int count = 0;
    stamp++;
    for (int s = 0; s < p * q; s++)
        if (mark[s] != stamp) {
            count++;
            for (int g = s; mark[g] != stamp; g = straight[site_of[g]] ? by_n[g] : by_c[g])
                mark[g] = stamp;
        }
    return count;
}

static int least;
static void every_set(int from, int left) {
    if (left == 0) {
        least = min(least, loops());
        return;
    }
    for (int z = from; z <= p - left; z++) {
        straight[z] = 1;
        every_set(z + 1, left - 1);
        straight[z] = 0;
    }
}

static bool one_loop(int u, int starts, int moves, mt19937& rng) {
    vector<int> order(p);
    for (int s = 0; s < starts; s++) {
        iota(order.begin(), order.end(), 0);
        shuffle(order.begin(), order.end(), rng);
        fill(straight.begin(), straight.end(), 0);
        for (int i = 0; i < u; i++) straight[order[i]] = 1;
        int now = loops();
        for (int m = 0; m < moves && now > 1; m++) {
            int i = rng() % u, j = u + rng() % (p - u);
            straight[order[i]] = 0, straight[order[j]] = 1;
            int then = loops();
            if (then <= now) {
                now = then;
                swap(order[i], order[j]);
            } else {
                straight[order[i]] = 1, straight[order[j]] = 0;
            }
        }
        if (now == 1) return true;
    }
    return false;
}

// The straight sites 0, d, ..., (u - 1)d. False when some coset of <c> holds none of them: the
// sites of the coset a are a + lambda r^k, so in the coordinate z/d the cosets without a
// straight site fill what the q intervals of length u that end at the points -lambda r^k / d
// leave free.
static bool run_covers(int u, int d) {
    long long lambda = r * power(r - 1, p - 2, p) % p, inv_d = power(d, p - 2, p);
    vector<long long> at(q);
    for (int k = 0; k < q; k++) at[k] = lambda * pw[k] % p * inv_d % p;
    sort(at.begin(), at.end());
    for (int k = 0; k < q; k++)
        if ((at[(k + 1) % q] - at[k] + p - 1) % p + 1 > u) return false;
    return true;
}

static long long runs_followed = 0;
static int run_step(int u) {
    for (int d = 1; d <= (p - 1) / 2; d++) {
        if (!run_covers(u, d)) continue;
        fill(straight.begin(), straight.end(), 0);
        for (int i = 0; i < u; i++) straight[(long long)i * d % p] = 1;
        runs_followed++;
        if (loops() == 1) return d;
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc >= 5 && !strcmp(argv[1], "least")) {
        p = atoi(argv[2]), q = atoi(argv[3]);
        int umax = atoi(argv[4]);
        for (r = 2; r < p && power(r, q, p) != 1; r++) {}
        setup();
        printf("p = %d, q = %d, r = %d, least number of loops for u = 1 .. %d:", p, q, r, umax);
        for (int u = 1; u <= umax; u++) {
            least = p * q;
            straight[0] = 1;
            every_set(1, u - 1);
            straight[0] = 0;
            printf(" %d", least);
            fflush(stdout);
        }
        printf("\n");
        return 0;
    }
    if (argc >= 5 && !strcmp(argv[1], "tours")) {
        q = atoi(argv[2]);
        int lo = atoi(argv[3]), hi = atoi(argv[4]);
        int starts = argc > 5 ? atoi(argv[5]) : 20, moves = argc > 6 ? atoi(argv[6]) : 20000;
        mt19937 rng(20240607);
        int cases = 0, in_line = 0, in_pair = 0;
        for (p = max(lo, q + 1); p < hi; p++) {
            if (!is_prime(p) || p % q != 1) continue;
            for (r = 2; r < p; r++) {
                if (power(r, q, p) != 1 || power(r, p - 2, p) < r) continue;
                setup();
                int tree = (p - 1 + q - 2) / (q - 1);
                int line = (2 * (p * q - 1) / (q + 1) + 1) / q, pair = (p * q + 1) / (2 * q);
                int u = tree;
                while (u < p && !one_loop(u, starts, moves, rng)) u++;
                cases++, in_line += u <= line, in_pair += u <= pair;
                printf("p = %d, r = %d: one loop with %d straight sites (from %d; line %d, "
                       "pair %d)%s\n", p, r, u, tree, line, pair,
                       u <= line ? "" : u <= pair ? "  over the line allowance" : "  over both");
                fflush(stdout);
            }
        }
        printf("q = %d, %d <= p < %d: %d cases, %d within the line allowance, %d within the "
               "pair allowance\n", q, lo, hi, cases, in_line, in_pair);
        return 0;
    }
    if (argc >= 5 && !strcmp(argv[1], "runs")) {
        q = atoi(argv[2]);
        int lo = atoi(argv[3]), hi = atoi(argv[4]);
        int cases = 0, in_line = 0, in_pair = 0;
        for (p = max(lo, q + 1); p < hi; p++) {
            if (!is_prime(p) || p % q != 1) continue;
            for (r = 2; r < p; r++) {
                if (power(r, q, p) != 1 || power(r, p - 2, p) < r) continue;
                setup();
                int tree = (p - 1 + q - 2) / (q - 1);
                int line = (int)((2 * ((long long)p * q - 1) / (q + 1) + 1) / q);
                int pair = (int)(((long long)p * q + 1) / (2 * q));
                int u = 0, d = 0;
                for (int v = line; v >= tree && !d; v--)
                    if ((d = run_step(v))) u = v;
                for (int v = line + 1; v <= pair && !d; v++)
                    if ((d = run_step(v))) u = v;
                cases++, in_line += d && u <= line, in_pair += d != 0;
                if (d)
                    printf("p = %d, r = %d: one loop with the %d straight sites 0, %d, 2 * %d, "
                           "... (line %d, pair %d)%s\n", p, r, u, d, d, line, pair,
                           u <= line ? "" : "  over the line allowance");
                else
                    printf("p = %d, r = %d: no run within the pair allowance %d\n", p, r, pair);
                fflush(stdout);
            }
        }
        printf("q = %d, %d <= p < %d: %d cases, %d with a run within the line allowance, %d "
               "within the pair allowance; %lld runs followed\n", q, lo, hi, cases, in_line,
               in_pair, runs_followed);
        return 0;
    }
    fprintf(stderr, "usage: %s least P Q UMAX | tours Q LO HI [STARTS [MOVES]] | runs Q LO HI\n",
            argv[0]);
    return 1;
}
