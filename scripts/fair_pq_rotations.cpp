// Hamiltonian paths of Cay(Z_p x| Z_q; n, c) with few edges of n, grown coset by coset.
//
// The elements are (a, k), a in Z/p, k in Z/q, with c: (a, k) -> (a, k + 1) and
// n: (a, k) -> (a + r^k, k), r of order q modulo p (the problem's note,
// notes/problems/gillibert-fair-traversal.md, "A weaker target for q >= 5": the fairness proof
// needs a Hamiltonian path with at most 2(pq - 1)/(q + 1) edges of n). A Hamiltonian path has at
// least p - 1 edges of n, since they must join the p cosets of <c>, and one with exactly p - 1
// passes through each coset once: that is a turning order.
//
// The search keeps a path and the cosets it has not met, each still a cycle of c. It starts
// with one coset cut open.
//   Extension   when an end of the path has an edge of n to a coset not yet met, the path takes
//               that edge and goes round the coset: one more edge of n.
//   Rotation    otherwise an end v takes an edge to a vertex u of the path, and u gives up its
//               edge towards v: again a path on the same vertices, with another end (Posa's
//               move). It costs one edge of n when the edge taken is of n and the edge given up
//               of c, nothing when both are of the same kind, and gives one back in the last
//               case.
// When no end can extend, every chain of at most DEPTH rotations is tried and the cheapest that
// leads to an extension is taken. Among several extensions the search prefers one whose new end
// can extend again. If no chain is found it starts again with other random choices. The result
// is tested from the definition of the graph: every vertex once, every step an edge.
//
// Usage:  g++ -O2 -std=c++17 -o fair_pq_rotations scripts/fair_pq_rotations.cpp
//         ./fair_pq_rotations Q LO HI [DEPTH]
// for every prime p = 1 mod Q with LO <= p < HI and every r of order Q, one of r, 1/r.
// DEPTH: 5 by default.
//
// What it shows, for the cases run (5 11 420, 7 29 400, 11 23 400, and 13 53 320): a path in
// every case, 134 in all, with far fewer edges of n than the bound allows: above the least
// number p - 1 by 6% on average and 9.4% at most for q = 5 (the bound allows 67%), by 10% and
// 15.1% for q = 7 (75%), by 14% and 20.3% for q = 11 (83%), by 13% and 18.9% for q = 13 (86%).
// Further up (5 11 1200, 7 29 1200, 13 53 900, 17 103 800) the search with DEPTH 5 misses 3 of
// 96, 4 of 96, 1 of 66 and 1 of 64 cases, and no path found goes over the bound (at most 24.2%
// above p - 1). Nothing is proved by it. The graph has degree 4, so the usual argument for this
// kind of search (the ends that rotations reach have many neighbours) is not available.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;

static int p, q, r, NV, max_depth;
static vector<int> pw;
static vector<char> met;  // met[a]: the path passes through the coset a

static inline int V(int x, int k) { return x * q + k; }
static inline bool edge_of_n(int a, int b) { return a % q == b % q; }

static void neighbours(int v, int out[4]) {
    int x = v / q, k = v % q;
    out[0] = V(x, (k + 1) % q);
    out[1] = V(x, (k + q - 1) % q);
    out[2] = V((x + pw[k]) % p, k);
    out[3] = V((x + p - pw[k]) % p, k);
}

// The neighbours by n of an end of the path that lie in cosets not yet met.
static int fresh(const vector<int>& path, bool front, int out[2]) {
    int nb[4], count = 0;
    neighbours(front ? path[0] : path.back(), nb);
    for (int i = 2; i < 4; i++)
        if (!met[nb[i] / q]) out[count++] = nb[i];
    return count;
}

static int best_cost, best_depth;
static vector<int> best_path;

// Every chain of rotations of length at most max_depth; keeps the cheapest that can extend.
static void rotate_search(const vector<int>& path, int depth, int cost) {
    int scratch[2];
    if (fresh(path, true, scratch) || fresh(path, false, scratch)) {
        if (cost < best_cost || (cost == best_cost && depth < best_depth)) {
            best_cost = cost;
            best_depth = depth;
            best_path = path;
        }
        return;
    }
    if (depth == max_depth || cost - (max_depth - depth) >= best_cost) return;
    int length = (int)path.size();
    vector<int> position(NV, -1);
    for (int i = 0; i < length; i++) position[path[i]] = i;
    for (int side = 0; side < 2; side++) {
        int v = side == 0 ? path[0] : path[length - 1];
        int nb[4];
        neighbours(v, nb);
        for (int j = 0; j < 4; j++) {
            int u = nb[j], i = position[u];
            if (i < 0) continue;
            vector<int> next = path;
            if (side == 0) {
                if (i <= 1) continue;
                reverse(next.begin(), next.begin() + i);
                rotate_search(next, depth + 1, cost + edge_of_n(v, u) - edge_of_n(path[i - 1], u));
            } else {
                if (i >= length - 2) continue;
                reverse(next.begin() + i + 1, next.end());
                rotate_search(next, depth + 1, cost + edge_of_n(v, u) - edge_of_n(path[i + 1], u));
            }
        }
    }
}

// From the definition of the graph: every vertex once, every step an edge. Returns the number
// of edges of n, or -1.
static int edges_of_n_if_path(const vector<int>& path) {
    if ((int)path.size() != NV) return -1;
    vector<char> seen(NV, 0);
    int count = 0;
    for (int i = 0; i < NV; i++) {
        if (seen[path[i]]) return -1;
        seen[path[i]] = 1;
        if (i + 1 == NV) break;
        int nb[4];
        neighbours(path[i], nb);
        if (find(nb, nb + 4, path[i + 1]) == nb + 4) return -1;
        count += edge_of_n(path[i], path[i + 1]);
    }
    return count;
}

static long long power(long long b, long long e) {
    long long result = 1;
    b %= p;
    while (e) {
        if (e & 1) result = result * b % p;
        b = b * b % p;
        e >>= 1;
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s Q LO HI [DEPTH]\n", argv[0]);
        return 2;
    }
    q = atoi(argv[1]);
    int lo = atoi(argv[2]), hi = atoi(argv[3]);
    max_depth = argc > 4 ? atoi(argv[4]) : 5;
    mt19937 rng(1);
    int found = 0, missed = 0;
    double worst = 0, total = 0;
    for (p = lo; p < hi; p++) {
        if (p % q != 1) continue;
        bool prime = true;
        for (int d = 2; d * d <= p; d++)
            if (p % d == 0) prime = false;
        if (!prime) continue;
        int g = 2;
        while (power(g, (p - 1) / q) == 1) g++;
        int r0 = (int)power(g, (p - 1) / q);
        for (int j = 1; j < q; j++) {
            r = (int)power(r0, j);
            if (r > power(r, p - 2)) continue;
            pw.assign(q, 1);
            for (int k = 1; k < q; k++) pw[k] = (int)((long long)pw[k - 1] * r % p);
            NV = p * q;
            int bound = 2 * (p * q - 1) / (q + 1);
            bool done = false;
            for (int start = 1; start <= 8 && !done; start++) {
                met.assign(p, 0);
                met[0] = 1;
                vector<int> path;
                for (int k = 0; k < q; k++) path.push_back(V(0, k));
                int stuck = 0, cost = 0;
                bool failed = false;
                for (int cosets = 1; cosets < p && !failed; cosets++) {
                    int scratch[2];
                    if (!fresh(path, true, scratch) && !fresh(path, false, scratch)) {
                        best_cost = 1 << 20;
                        best_depth = 1 << 20;
                        rotate_search(path, 0, 0);
                        if (best_cost == 1 << 20) {
                            failed = true;
                            break;
                        }
                        path = best_path;
                        cost += best_cost;
                        stuck++;
                    }
                    int best_score = -1;
                    vector<int> best_next;
                    for (int side = 0; side < 2; side++) {
                        int targets[2];
                        int count = fresh(path, side == 0, targets);
                        for (int a = 0; a < count; a++)
                            for (int dir = -1; dir <= 1; dir += 2) {
                                int x = targets[a] / q, k = targets[a] % q;
                                vector<int> round;  // the coset, from the vertex reached
                                for (int i = 0; i < q; i++)
                                    round.push_back(V(x, ((k + dir * i) % q + q) % q));
                                vector<int> next;
                                if (side == 0) {
                                    next.assign(round.rbegin(), round.rend());
                                    next.insert(next.end(), path.begin(), path.end());
                                } else {
                                    next = path;
                                    next.insert(next.end(), round.begin(), round.end());
                                }
                                met[x] = 1;
                                int score = 2 * fresh(next, side == 0, scratch) + (int)(rng() & 1);
                                met[x] = 0;
                                if (score > best_score) {
                                    best_score = score;
                                    best_next = next;
                                }
                            }
                    }
                    path = best_next;
                    for (int v : path) met[v / q] = 1;
                }
                if (failed) continue;
                int count_n = edges_of_n_if_path(path);
                if (count_n < 0 || count_n != p - 1 + cost) {
                    printf("p=%d q=%d r=%d: THE TEST OF THE PATH FAILED\n", p, q, r);
                    return 1;
                }
                double over = 100.0 * (count_n - (p - 1)) / (p - 1);
                printf("p=%d q=%d r=%d: path with %d edges of n (least %d, +%.1f%%; bound %d), "
                       "stuck %d times, start %d%s\n",
                       p, q, r, count_n, p - 1, over, bound, stuck, start,
                       count_n <= bound ? "" : " OVER THE BOUND");
                worst = max(worst, over);
                total += over;
                found++;
                done = true;
            }
            if (!done) {
                missed++;
                printf("p=%d q=%d r=%d: not found in 8 starts\n", p, q, r);
            }
            fflush(stdout);
        }
    }
    printf("q=%d, primes in [%d, %d): found %d, not found %d; above the least number of edges of n "
           "by %.1f%% on average, %.1f%% at most\n",
           q, lo, hi, found, missed, found ? total / found : 0.0, worst);
    return 0;
}
