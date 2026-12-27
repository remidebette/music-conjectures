// Order pq, the set {n, c}: squares drawn at random, then any square that lowers the number of loops.
//
// The setting and the squares are those of scripts/fair_pq_crystal.py and of the note
// (notes/problems/gillibert-fair-traversal.md, "Joins that need no count"): the elements are
// (a, k), a in Z/p, k in Z/q; a square of level k and base b gives up the edge of c between the
// levels k and k + 1 at its four cosets b, b + r^k, b + r^k + r^(k+1), b + r^(k+1) and takes four
// edges of n. It *fits* when none of these edges of c was given up and none of these edges of n
// was taken. A set of s squares that fit, with one loop at the end, is a Hamiltonian cycle with
// 4 s edges of n; the bound of the line asks for s <= p q / (2 (q + 1)).
//
// The question here is how much choice there is, and how it grows with q: a coset lies in 4 q
// squares whatever p is. Two phases, with no rule in either:
//
//   first    all the p q squares in a random order; a square is put in when it fits and its four
//            cosets lie on four different loops (the join "four": it always gives one loop);
//   finish   as long as there are two loops or more: the squares in a random order from a random
//            place, and the first one that fits and lowers the number of loops is put in.
//
// The loops are kept exactly: every element knows its loop and its place on it, so what a square
// would do is read off the four edges it gives up (their loops, their order on them and their
// directions) without following the loops; the loops a square has changed are followed again.
// At the end the loops are counted once more from the edges alone.
//
// Usage:   g++ -O2 -std=c++17 -o fair_pq_random scripts/fair_pq_random.cpp
//          ./fair_pq_random Q LO HI [SEEDS] [STEP]
//              every STEP-th case (p, r), p = 1 mod Q prime with LO <= p < HI, r of order Q (one
//              of r, 1/r), with the seeds 1 to SEEDS (1 and 1 when left out). One line for a run
//              that ends with several loops or outside the bound, then the totals: the share of
//              the cosets left alone after the first phase, the most of the bound used, and, for
//              the cosets outside the largest loop after the first phase, the least and the
//              median number of squares through one of them that fit and lower the number of loops.
//
// Results (nothing here is a proof):
//   5 11 1000 2        160 runs: several loops at the end in 11
//   5 1000 3000        126 runs: several loops at the end in 24
//   7 29 1000 2        168 runs: one loop in all, at most 0.90 of the bound
//   7 5000 6000 1 2    24 runs: one loop in all, at most 0.87
//   11 23 1000 2       170 runs: one loop in all, at most 0.95
//   13 53 1500 2       240 runs: one loop in all, at most 0.82
//   17 100 1500 2      256 runs: one loop in all, at most 0.84
//   17 9000 10000 1 4  14 runs: one loop in all, at most 0.78
//   23 100 1500 2      264 runs: one loop in all, at most 0.78
//   31 100 2000 2      270 runs: one loop in all, at most 0.76
//   47 100 3000 1 2    127 runs: one loop in all, at most 0.75
// The first phase leaves between 0.08 (q = 5) and 0.03 (q = 47) of the cosets alone. About half
// of the squares through a coset outside the largest loop then fit and take it in: the median,
// averaged over the runs, is 5.3 of 20 for q = 5, 10.0 of 28 for q = 7, 32.2 of 68 for q = 17,
// 61.7 of 124 for q = 31 and 95.6 of 188 for q = 47. The least over the cosets of a run falls
// as p grows with q fixed: on average 1.7 for q = 5 and p < 1000, and 0.6 for 1000 <= p < 3000;
// 4.9 for q = 7 and p < 1000, and 2.6 near p = 5500; 23.1 for q = 17 and p < 1500, and 18.4
// near p = 9500. So chance alone cannot serve every p for one q: for p large enough some coset
// has no such square, and the finish then needs a change nearby.

#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>

#include "fair_pq.h"

static int p, q;
static std::vector<long long> powers;
static std::vector<std::array<int, 2>> near_;  // the two neighbours of an element on its loop
static std::vector<int> loop_, place, length;  // the loop of an element, its place on it; lengths
static std::vector<char> cut, taken;           // edges of c given up, edges of n taken
static int next_loop;

static inline int element(int a, int k) { return a * q + k; }

static void corners(int b, int k, int c[4]) {
    long long x = powers[k], y = powers[(k + 1) % q];
    c[0] = b;
    c[1] = (int)((b + x) % p);
    c[2] = (int)((b + x + y) % p);
    c[3] = (int)((b + y) % p);
}

static void follow(int start, int name) {
    int before = -1, v = start, i = 0;
    do {
        loop_[v] = name;
        place[v] = i++;
        int next = near_[v][0] == before ? near_[v][1] : near_[v][0];
        before = v;
        v = next;
    } while (v != start);
    if (name < 0) return;
    if ((int)length.size() <= name) length.resize(name + 1);
    length[name] = i;
}

static bool fits(int k, const int c[4]) {
    int up = (k + 1) % q;
    for (int i = 0; i < 4; i++)
        if (cut[element(c[i], k)]) return false;
    return !taken[element(c[0], k)] && !taken[element(c[3], k)] && !taken[element(c[1], up)] &&
           !taken[element(c[0], up)];
}

// The number of loops that the loops through the square become; `met` is their number before.
static int effect(int k, const int c[4], int& met) {
    int up = (k + 1) % q, tail[4], name[4];
    for (int i = 0; i < 4; i++) {
        int u = element(c[i], k), v = element(c[i], up);
        name[i] = loop_[u];
        tail[i] = place[v] == (place[u] + 1) % length[name[i]] ? u : v;
    }
    // The eight ends: 2 i is the tail of the edge i and 2 i + 1 its head. What is left of a loop
    // goes from the head of one of its edges to the tail of the next one.
    int arc[8], order[4] = {0, 1, 2, 3};
    std::sort(order, order + 4, [&](int a, int b) {
        return name[a] != name[b] ? name[a] < name[b] : place[tail[a]] < place[tail[b]];
    });
    met = 0;
    for (int i = 0; i < 4;) {
        int j = i;
        while (j < 4 && name[order[j]] == name[order[i]]) j++;
        met++;
        for (int t = i; t < j; t++) {
            int a = order[t], b = order[t + 1 < j ? t + 1 : i];
            arc[2 * a + 1] = 2 * b;
            arc[2 * b] = 2 * a + 1;
        }
        i = j;
    }
    auto end = [&](int i, int level) { return tail[i] == element(c[i], level) ? 2 * i : 2 * i + 1; };
    int edge[8];
    auto link = [&](int a, int b) { edge[a] = b, edge[b] = a; };
    link(end(0, k), end(1, k));
    link(end(3, k), end(2, k));
    link(end(1, up), end(2, up));
    link(end(0, up), end(3, up));
    bool seen[8] = {};
    int cycles = 0;
    for (int s = 0; s < 8; s++)
        if (!seen[s]) {
            cycles++;
            for (int v = s; !seen[v];) {
                seen[v] = true;
                int w = arc[v];
                seen[w] = true;
                v = edge[w];
            }
        }
    return cycles;
}

static void exchange(int k, const int c[4]) {
    int up = (k + 1) % q, u[4], v[4];
    auto replace = [&](int x, int old, int by) { near_[x][near_[x][0] == old ? 0 : 1] = by; };
    for (int i = 0; i < 4; i++) {
        u[i] = element(c[i], k);
        v[i] = element(c[i], up);
        cut[u[i]] = 1;
    }
    replace(u[0], v[0], u[1]), replace(u[1], v[1], u[0]);
    replace(u[3], v[3], u[2]), replace(u[2], v[2], u[3]);
    replace(v[1], u[1], v[2]), replace(v[2], u[2], v[1]);
    replace(v[0], u[0], v[3]), replace(v[3], u[3], v[0]);
    taken[u[0]] = taken[u[3]] = taken[v[1]] = taken[v[0]] = 1;
    for (int i = 0; i < 4; i++)
        for (int x : {u[i], v[i]})
            if (loop_[x] >= 0) follow(x, -1);  // the loops made: no name yet
    for (int i = 0; i < 4; i++)
        for (int x : {u[i], v[i]})
            if (loop_[x] < 0) follow(x, next_loop++);
}

// The loops, counted from the edges of c kept and the edges of n taken alone; -1 if an element
// does not have two edges.
static int count_loops() {
    int n = p * q;
    std::vector<std::array<int, 2>> edges(n, std::array<int, 2>{-1, -1});
    auto add = [&](int x, int y) {
        for (int z : {0, 1}) {
            int& slot = edges[z ? y : x][edges[z ? y : x][0] < 0 ? 0 : 1];
            if (slot >= 0) return false;
            slot = z ? x : y;
        }
        return true;
    };
    for (int a = 0; a < p; a++)
        for (int k = 0; k < q; k++) {
            int x = element(a, k);
            if (!cut[x] && !add(x, element(a, (k + 1) % q))) return -1;
            if (taken[x] && !add(x, element((int)((a + powers[k]) % p), k))) return -1;
        }
    std::vector<char> seen(n, 0);
    int loops = 0;
    for (int s = 0; s < n; s++) {
        if (edges[s][1] < 0) return -1;
        if (seen[s]) continue;
        loops++;
        for (int before = -1, v = s; !seen[v];) {
            seen[v] = 1;
            int next = edges[v][0] == before ? edges[v][1] : edges[v][0];
            before = v;
            v = next;
        }
    }
    return loops;
}

struct Run {
    int loops, squares, alone, outside, least, median;
};

static Run run(long long r, int seed) {
    int n = p * q, c[4], met;
    std::mt19937_64 random(seed);
    powers.assign(q, 1);
    for (int k = 1; k < q; k++) powers[k] = powers[k - 1] * r % p;
    near_.assign(n, {0, 0});
    loop_.assign(n, 0);
    place.assign(n, 0);
    length.assign(p, q);
    cut.assign(n, 0);
    taken.assign(n, 0);
    next_loop = p;
    for (int a = 0; a < p; a++)
        for (int k = 0; k < q; k++) {
            near_[element(a, k)] = {element(a, (k + 1) % q), element(a, (k + q - 1) % q)};
            loop_[element(a, k)] = a;
            place[element(a, k)] = k;
        }
    std::vector<int> order(n);
    std::iota(order.begin(), order.end(), 0);
    std::shuffle(order.begin(), order.end(), random);
    Run out = {p, 0, 0, 0, 0, 0};
    for (int o : order) {
        corners(o / q, o % q, c);
        if (fits(o % q, c) && effect(o % q, c, met) == 1 && met == 4) {
            exchange(o % q, c);
            out.loops -= 3;
            out.squares++;
        }
    }
    int largest = loop_[0];
    for (int a = 0; a < p; a++) {
        int name = loop_[element(a, 0)];
        if (length[name] > length[largest]) largest = name;
        out.alone += length[name] == q;
    }
    std::vector<int> takers;
    for (int a = 0; a < p; a++) {
        if (loop_[element(a, 0)] == largest) continue;
        int count = 0;
        for (int k = 0; k < q; k++) {
            long long x = powers[k], y = powers[(k + 1) % q], shift[4] = {0, x, x + y, y};
            for (int j = 0; j < 4; j++) {
                corners((int)(((a - shift[j]) % p + p) % p), k, c);
                if (fits(k, c) && effect(k, c, met) < met) count++;
            }
        }
        takers.push_back(count);
    }
    std::sort(takers.begin(), takers.end());
    out.outside = (int)takers.size();
    if (out.outside) out.least = takers[0], out.median = takers[takers.size() / 2];
    while (out.loops > 1) {
        int start = (int)(random() % n), found = -1, gain = 0;
        for (int t = 0; t < n && found < 0; t++) {
            int o = order[(start + t) % n];
            corners(o / q, o % q, c);
            if (!fits(o % q, c)) continue;
            int cycles = effect(o % q, c, met);
            if (cycles < met) found = o, gain = met - cycles;
        }
        if (found < 0) break;
        corners(found / q, found % q, c);
        exchange(found % q, c);
        out.loops -= gain;
        out.squares++;
    }
    if (count_loops() != out.loops) {
        std::printf("the count of the loops is wrong for p = %d, r = %lld\n", p, r);
        std::exit(1);
    }
    return out;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::printf("usage: %s Q LO HI [SEEDS] [STEP]\n", argv[0]);
        return 1;
    }
    q = std::atoi(argv[1]);
    int lo = std::atoi(argv[2]), hi = std::atoi(argv[3]);
    int seeds = argc > 4 ? std::atoi(argv[4]) : 1, step = argc > 5 ? std::atoi(argv[5]) : 1;
    int cases = 0, runs = 0, several = 0, over = 0;
    double most = 0, alone = 0, least = 0, median = 0;
    for (p = lo; p < hi; p++) {
        if (p % q != 1 || !is_prime(p)) continue;
        long long r0 = element_of_order(p, q), r = 1;
        for (int j = 1; j < q; j++) {
            r = r * r0 % p;
            if (power(r, p - 2, p) < r || cases++ % step) continue;
            for (int seed = 1; seed <= seeds; seed++) {
                Run out = run(r, seed);
                double used = out.squares * 2.0 * (q + 1) / ((double)p * q);
                runs++;
                alone += (double)out.alone / p;
                least += out.least;
                median += out.median;
                if (out.loops > 1) several++;
                else if (used > 1) over++;
                if (out.loops == 1 && used > most) most = used;
                if (out.loops > 1 || used > 1)
                    std::printf("p = %d, r = %lld, seed %d: %d loops at the end, %d squares, %.3f of the bound\n",
                                p, r, seed, out.loops, out.squares, used);
            }
        }
    }
    if (!runs) return 0;
    std::printf("q = %d, %d <= p < %d: %d runs, several loops at the end in %d, one loop outside the bound in %d, "
                "at most %.3f of the bound used\n", q, lo, hi, runs, several, over, most);
    std::printf("left alone by the first phase: %.3f of the cosets; squares that take in a coset outside the "
                "largest loop: least %.1f, median %.1f on average over the runs, of %d through a coset\n",
                alone / runs, least / runs, median / runs, 4 * q);
    return 0;
}
