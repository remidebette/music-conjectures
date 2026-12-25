// Hamiltonian paths of Cay(Z_p x| Z_q; n, c) with few edges of n: one level cycle, cut into runs.
//
// The elements are (a, k), a in Z/p, k in Z/q, with c: (a, k) -> (a, k + 1) and
// n: (a, k) -> (a + r^k, k), r of order q modulo p (the problem's note,
// notes/problems/gillibert-fair-traversal.md, "A weaker target for q >= 5": a Hamiltonian path
// with at most 2(pq - 1)/(q + 1) edges of n, for every r, is what the fairness proof needs).
// "Column a" is the coset {(a, k)}, "level k" the set {(a, k)}. q >= 5.
//
// A design is
//   R        a set of edges {(x, 0), (x + 1, 0)} of the cycle of level 0, no two with a common
//            end (the edges taken out: level 0 is left as |R| runs),
//   U1, U2   a splitting in two of the 2|R| columns at the ends of those edges,
//   h1, h2   two columns, the holes,
// such that the columns of U1 and h1 cut the cycle h1, h1 + r, h1 + 2r, ... into pieces of even
// size, and those of U2 and h2 cut the cycle h2, h2 + 1/r, h2 + 2/r, ... into pieces of even
// size. Its edges are: level 0 without R; in every column the c-edges between levels 1, 2, ...,
// q - 1; for a column of U1 the c-edge between levels 0 and 1, for a column of U2 the one between
// levels q - 1 and 0; at level 1 the pieces of the first cycle paired off two by two ("dominoes"),
// at level q - 1 those of the second. Every vertex then has two edges, except (h1, 1) and
// (h2, q - 1) which have one: the design is one path and some cycles, and a Hamiltonian path when
// it is in one piece. It has 2p - 1 - 2|R| edges of n, so the bound asks for about p/(q + 1) edges
// taken out, a run of about q + 1 columns on average. With every second edge taken out, each
// column is passed once and the columns come in an order whose steps are alternately +-1 and one
// of +-r, +-1/r: the three-step orders of scripts/fair_pq_three_steps.py are that extreme case.
//
// The search starts from R empty and two holes drawn at random (the whole cycle of level 0, a
// path, and loops of dominoes), and adds to R by two moves, each allowed when the pieces stay
// even:
//   single edge   {x, x + 1}, both ends into U1, or both into U2 (the dominoes between them move
//                 by one place);
//   square        {x, x + 1} and {w, w + 1} with w = x +- r, the four ends into U1 (two dominoes
//                 go), or w = x +- 1/r and the four ends into U2.
// It takes a move that lowers the number of pieces most (stopping at the first that lowers it by
// two), else one that keeps it, and starts again with other holes after 40 moves in a row that
// lower nothing. Once in one piece it goes on with moves that keep one piece until the number of
// edges of n is within the bound. The result is tested from the definition of the graph: every
// edge is an edge of n or of c, two vertices have one edge and the others two, one piece, and
// the count of edges of n.
//
// Usage:  g++ -O2 -std=c++17 -o fair_pq_runs scripts/fair_pq_runs.cpp
//         ./fair_pq_runs Q LO HI [ATTEMPTS [MOVES]]
//         ./fair_pq_runs all LO HI [ATTEMPTS [MOVES]]
//         ./fair_pq_runs odd LO HI [ATTEMPTS [MOVES]]
// for every prime p = 1 mod Q with LO <= p < HI and every r of order Q, one of r, 1/r (the map
// (a, k) -> (a, -k) exchanges them). ATTEMPTS: starts allowed (default 40). MOVES: 1 squares
// only, 2 single edges only, 3 both (default).
//
// The design only uses the steps 1, r and 1/r, at three levels, and the bound asks least of |R|
// for q = 5: one design with |R| >= (p - 2)/6 serves every q. The mode `all` tests that
// statement for every prime p in the range and every residue r other than 0, 1, -1 (one of r,
// -r, 1/r, -1/r), of any order: five levels, the steps 1 at level 0, r at level 1 and 1/r at
// level 4, the bound of q = 5. It prints the cases not found and the count.
//
// Neither that p is prime nor that the two other steps are inverse to each other is used by the
// design. The mode `odd` tests the same statement on Z/n for every odd n in the range and every
// two steps a <= b with 1 < a, b < n/2, each coprime to n (a at level 1, b at level 4; changing
// a sign or exchanging the two levels gives the other pairs).
//
// What it shows, for the cases run (5 11 1200, 7 29 1200, 11 23 1000, 13 53 900, 17 103 800,
// 19 191 800, 23 47 700; five minutes in all): a path within the bound is found in each of the
// 536 cases, in the first start for 510 of them and within 14 starts for all. With squares only
// (MOVES 1), q = 7, p = 211, r = 144 and q = 13, p = 313, r = 280 are not found in 50 starts.
// `all 5 300`: found for each of the 2,037 classes of residues, r^2 = -1 among them (for which
// there is no order with three step sizes). `odd 9 120 3000`: found for each of the 23,820 cases
// (within 60 starts for all but six, each with a = b = (n - 1)/2). Nothing is proved by it: the search is by trial,
// and a case not found would decide nothing.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;

static int p, q, r, rinv, NV;
static bool all_residues = false;  // the modes `all`, `odd`: the steps are 1, r and rinv
static vector<array<int, 2>> nb;  // the at most two neighbours of each vertex, -1 for none
static vector<int> mark;
static int stamp = 0;

static inline int V(int x, int k) { return x * q + k; }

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

static void add_edge(int a, int b) {
    for (int i = 0; i < 2; i++)
        if (nb[a][i] < 0) { nb[a][i] = b; break; }
    for (int i = 0; i < 2; i++)
        if (nb[b][i] < 0) { nb[b][i] = a; break; }
}

static int pieces() {
    static vector<int> stack;
    int count = 0;
    stamp++;
    for (int v = 0; v < NV; v++) {
        if (mark[v] == stamp) continue;
        count++;
        stack.assign(1, v);
        mark[v] = stamp;
        while (!stack.empty()) {
            int u = stack.back();
            stack.pop_back();
            for (int i = 0; i < 2; i++) {
                int w = nb[u][i];
                if (w >= 0 && mark[w] != stamp) { mark[w] = stamp; stack.push_back(w); }
            }
        }
    }
    return count;
}

struct Design {
    vector<char> out, in1, in2;  // out[x]: the edge {x, x + 1} of level 0 is in R; in1, in2: U1, U2
    int h1, h2;
};

// The dominoes along hole, hole + step, hole + 2 step, ..., cut at the columns of `in`.
// False when a piece is odd. Adds the edges at level `lev` when `make`.
static bool dominoes(const vector<char>& in, int hole, int step, int lev, bool make) {
    int x = hole, run = 0;
    for (int j = 1; j <= p; j++) {
        int y = (x + step) % p;
        if (j == p || in[y]) {
            if (run & 1) return false;
            run = 0;
        } else {
            run++;
            if (make && run % 2 == 0) add_edge(V(x, lev), V(y, lev));
        }
        x = y;
    }
    return true;
}

static bool even_pieces(const Design& d) {
    return dominoes(d.in1, d.h1, r, 1, false) && dominoes(d.in2, d.h2, rinv, q - 1, false);
}

static void build(const Design& d) {
    nb.assign(NV, {-1, -1});
    for (int x = 0; x < p; x++) {
        if (!d.out[x]) add_edge(V(x, 0), V((x + 1) % p, 0));
        for (int k = 1; k < q - 1; k++) add_edge(V(x, k), V(x, k + 1));
        if (d.in1[x]) add_edge(V(x, 0), V(x, 1));
        if (d.in2[x]) add_edge(V(x, 0), V(x, q - 1));
    }
    dominoes(d.in1, d.h1, r, 1, true);
    dominoes(d.in2, d.h2, rinv, q - 1, true);
}

static int edges_of_n() {
    int count = 0;
    for (int v = 0; v < NV; v++)
        for (int i = 0; i < 2; i++) {
            int w = nb[v][i];
            if (w > v && w % q == v % q) count++;
        }
    return count;
}

struct Move {
    int lev, x, w;  // lev 1: ends into U1, lev q - 1: into U2; w < 0: single edge, else square
};

static bool do_move(Design& d, const Move& m) {
    vector<char>& in = m.lev == 1 ? d.in1 : d.in2;
    int hole = m.lev == 1 ? d.h1 : d.h2;
    int cols[4] = {m.x, (m.x + 1) % p, m.w, m.w < 0 ? -1 : (m.w + 1) % p};
    int ncols = m.w < 0 ? 2 : 4;
    for (int i = 0; i < ncols; i++)
        if (d.in1[cols[i]] || d.in2[cols[i]] || cols[i] == hole) return false;
    if (ncols == 4 && (m.w == cols[1] || cols[3] == m.x)) return false;
    for (int i = 0; i < ncols; i++) in[cols[i]] = 1;
    d.out[m.x] = 1;
    if (ncols == 4) d.out[m.w] = 1;
    return true;
}

static void undo_move(Design& d, const Move& m) {
    vector<char>& in = m.lev == 1 ? d.in1 : d.in2;
    in[m.x] = in[(m.x + 1) % p] = 0;
    d.out[m.x] = 0;
    if (m.w >= 0) {
        in[m.w] = in[(m.w + 1) % p] = 0;
        d.out[m.w] = 0;
    }
}

// From the definition of the graph: legal edges, two ends, one piece, the count of edges of n.
static bool is_path_within(const Design& d, int bound) {
    vector<int> pw(q, 1);
    for (int k = 1; k < q; k++) pw[k] = (int)((long long)pw[k - 1] * r % p);
    if (all_residues) pw[q - 1] = rinv;
    int ends = 0;
    for (int v = 0; v < NV; v++) {
        int degree = (nb[v][0] >= 0) + (nb[v][1] >= 0);
        if (degree == 1) ends++;
        else if (degree != 2) return false;
        if (degree == 2 && nb[v][0] == nb[v][1]) return false;
        for (int i = 0; i < 2; i++) {
            int w = nb[v][i];
            if (w < 0) continue;
            int x1 = v / q, k1 = v % q, x2 = w / q, k2 = w % q;
            bool edge_c = x1 == x2 && ((k1 - k2 + q) % q == 1 || (k2 - k1 + q) % q == 1);
            bool edge_n = k1 == k2 && ((x1 - x2 + p) % p == pw[k1] || (x2 - x1 + p) % p == pw[k1]);
            if (!edge_c && !edge_n) return false;
        }
    }
    int taken_out = (int)count(d.out.begin(), d.out.end(), 1);
    int count_n = edges_of_n();
    return ends == 2 && pieces() == 1 && count_n == 2 * p - 1 - 2 * taken_out && count_n <= bound;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s Q LO HI [ATTEMPTS [MOVES]]\n", argv[0]);
        return 2;
    }
    bool odd_mode = string(argv[1]) == "odd";
    all_residues = odd_mode || string(argv[1]) == "all";
    q = all_residues ? 5 : atoi(argv[1]);
    int lo = atoi(argv[2]), hi = atoi(argv[3]);
    int attempts = argc > 4 ? atoi(argv[4]) : 40;
    int kinds = argc > 5 ? atoi(argv[5]) : 3;
    if (q < 5) {
        fprintf(stderr, "Q must be a prime, 5 or more\n");
        return 2;
    }
    mt19937 rng(1);
    int found = 0, missed = 0;
    for (p = lo; p < hi; p++) {
        if (!all_residues && p % q != 1) continue;
        bool prime = p >= 5;
        for (int d = 2; d * d <= p; d++)
            if (p % d == 0) prime = false;
        if (odd_mode ? p % 2 == 0 || p < 9 : !prime) continue;
        vector<array<int, 2>> steps;  // the steps at level 1 and at level q - 1
        if (odd_mode) {
            for (int a = 2; 2 * a < p; a++)
                for (int b = a; 2 * b < p; b++)
                    if (gcd(a, p) == 1 && gcd(b, p) == 1) steps.push_back({a, b});
        } else if (all_residues) {
            for (int x = 2; x <= p - 2; x++) {
                int inv = (int)power(x, p - 2);
                if (x <= inv && x <= p - x && x <= p - inv) steps.push_back({x, inv});
            }
        } else {
            int g = 2;
            while (power(g, (p - 1) / q) == 1) g++;
            int r0 = (int)power(g, (p - 1) / q);
            for (int j = 1; j < q; j++) {
                int x = (int)power(r0, j), inv = (int)power(x, p - 2);
                if (x <= inv) steps.push_back({x, inv});
            }
        }
        for (auto step_pair : steps) {
            r = step_pair[0];
            rinv = step_pair[1];
            NV = p * q;
            mark.assign(NV, 0);
            int bound = 2 * (p * q - 1) / (q + 1);
            vector<Move> moves;
            for (int lev : {1, q - 1}) {
                int step = lev == 1 ? r : rinv;
                for (int x = 0; x < p; x++) {
                    if (kinds & 2) moves.push_back({lev, x, -1});
                    if (kinds & 1)
                        for (int diff : {step, p - step}) {
                            int w = (x + diff) % p;
                            if (w > x) moves.push_back({lev, x, w});
                        }
                }
            }
            bool done = false;
            int attempt = 0, singles = 0, squares = 0, count_n = 0;
            while (attempt < attempts && !done) {
                attempt++;
                Design d;
                d.out.assign(p, 0);
                d.in1.assign(p, 0);
                d.in2.assign(p, 0);
                d.h1 = (int)(rng() % p);
                d.h2 = (int)(rng() % p);
                build(d);
                int current = pieces(), stall = 0;
                singles = squares = 0;
                // One move: the best that lowers the number of pieces, else (or at once, when
                // `any_neutral`) one that keeps it. False when there is none.
                auto step_once = [&](bool any_neutral) {
                    shuffle(moves.begin(), moves.end(), rng);
                    int best = -1, best_count = current;
                    vector<int> neutral;
                    for (int i = 0; i < (int)moves.size(); i++) {
                        if (!do_move(d, moves[i])) continue;
                        if (even_pieces(d)) {
                            build(d);
                            int c2 = pieces();
                            if (c2 < best_count) { best_count = c2; best = i; }
                            else if (c2 == current) neutral.push_back(i);
                        }
                        undo_move(d, moves[i]);
                        if (best >= 0 && best_count <= current - 2) break;
                        if (any_neutral && !neutral.empty()) break;
                    }
                    int pick = best;
                    if (pick < 0 && !neutral.empty()) pick = neutral[rng() % neutral.size()];
                    if (pick < 0) return false;
                    do_move(d, moves[pick]);
                    (moves[pick].w < 0 ? singles : squares)++;
                    if (best >= 0) { current = best_count; stall = 0; }
                    else stall++;
                    return true;
                };
                while (current > 1 && stall < 40)
                    if (!step_once(false)) break;
                if (current != 1) continue;
                build(d);
                count_n = edges_of_n();
                while (count_n > bound) {
                    if (!step_once(true)) break;
                    build(d);
                    count_n = edges_of_n();
                }
                if (count_n > bound) continue;
                if (!is_path_within(d, bound)) {
                    printf("p=%d q=%d r=%d: THE TEST OF THE PATH FAILED\n", p, q, r);
                    return 1;
                }
                done = true;
            }
            if (done) {
                found++;
                if (!all_residues)
                    printf("p=%d q=%d r=%d: path with %d edges of n (bound %d), %d single edges "
                           "and %d squares, start %d\n",
                           p, q, r, count_n, bound, singles, squares, attempt);
            } else {
                missed++;
                if (odd_mode)
                    printf("n=%d a=%d b=%d: not found in %d starts\n", p, r, rinv, attempts);
                else
                    printf("p=%d q=%d r=%d: not found in %d starts\n", p, q, r, attempts);
            }
            fflush(stdout);
        }
    }
    printf("%s%s, %s in [%d, %d): found %d, not found %d\n",
           odd_mode ? "every two steps, bound of q=" : all_residues ? "every r, bound of q=" : "q=",
           all_residues ? "5" : argv[1], odd_mode ? "odd n" : "primes", lo, hi, found, missed);
    return 0;
}
