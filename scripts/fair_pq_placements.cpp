// One run of straight sites, as a question on q points of a circle: is there a placement of the
// points for which the run gives one loop whatever the exact numbers are?
//
// The setting is that of fair_pq_directed.cpp (directed Hamiltonian cycles of Cay(Z_p x| Z_q; n, c),
// straight sites and turn sites; notes/problems/gillibert-fair-traversal.md, "Straight sites in a
// run along a progression"). With the straight sites 0, d, ..., (u - 1)d, divide the sites by d:
// the run is the interval [0, u) of Z/p and the direction k is a step s_k, the sum of the q steps
// being 0 modulo p. Name a coset of <c> by y and let a_k = -(s_1 + ... + s_k), so that its
// element of level k sits at the site y - a_k. The walk is then, on the pairs (y, k):
//   if (y - a_k) mod p < u, go to (y + s_k, k), with s_k = a_(k-1) - a_k; otherwise to (y, k + 1).
// Nothing here uses that the steps come from a residue r of order q: any q points a_k of Z/p
// and any u give a permutation, and this program counts its loops for points of our choosing.
//
// When the points go round the circle once, in the order of the levels, the steps are the gaps
// g_k between neighbours (they add up to p) and the count is that of a map Y of Z/p: a residue
// at t past the start of the gap of length g moves by h g, h the least number with t + h g >= u.
// In words: every gap is turned inside itself by -u, then the circle is turned by u.
//
// Usage:  g++ -O2 -std=c++17 -o fair_pq_placements scripts/fair_pq_placements.cpp
//         ./fair_pq_placements check [CASES [SEED]]
//             CASES (2000) random sets of gaps and values of u, q = 3, 5, 7: the loops of the
//             walk on the pairs against the cycles of Y.
//         ./fair_pq_placements sample Q SHAPES REPS [NOISE [SEED]]
//             SHAPES placements drawn at random (the q points as fractions of the circle, in
//             any order of the levels, and u/p, such that no two neighbours are further than u
//             apart and u/p < 1/2); each is tried REPS times with a prime p between 3000 and
//             6000 and every point and u moved at random by at most NOISE (0.004) of p. Prints
//             the placements that give one loop most often, and the share of one loop overall.
//         ./fair_pq_placements fit Q FREE CASES [SEED]
//             gaps in the order of the levels, all dividing u but FREE of them, with p prime
//             and u <= (p - 1)/2: how many of CASES give one loop.
//
// What it shows (seed 1 unless said):
//   check                    2000 cases, 0 differences
//   sample 5 1500 30         best placement one loop in 15 of 30, share of one loop 0.196
//   sample 7 800 30          best 10 of 29, share 0.163
//   sample 3 1500 30         no case with one loop
//   fit 5 0 3000             3000 of 3000 (Y is then the turn of the circle by u, and p is prime)
//   fit 5 1 3000             1941 of 3000
//   fit 5 2 3000             1472 of 3000
// So no placement of the q points makes one run safe: where a run gives one loop depends on the
// exact numbers, and one gap out of fit is already enough for that.

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>

#include "fair_pq.h"

// The loops of the walk on the pairs (y, k) for the points a_0, ..., a_(q-1) and the run [0, u).
static int loops_of_walk(int p, const std::vector<int>& a, int u) {
    int q = (int)a.size();
    std::vector<int> step(q);
    for (int k = 0; k < q; k++) step[k] = ((a[(k + q - 1) % q] - a[k]) % p + p) % p;
    std::vector<char> seen((size_t)p * q, 0);
    int loops = 0;
    for (int y0 = 0; y0 < p; y0++)
        for (int k0 = 0; k0 < q; k0++) {
            if (seen[(size_t)y0 * q + k0]) continue;
            loops++;
            int y = y0, k = k0;
            while (!seen[(size_t)y * q + k]) {
                seen[(size_t)y * q + k] = 1;
                int past = y - a[k];
                if (past < 0) past += p;
                if (past < u) {
                    y += step[k];
                    if (y >= p) y -= p;
                } else if (++k == q) {
                    k = 0;
                }
            }
        }
    return loops;
}

// The cycles of Y for gaps laid one after the other round the circle.
static int cycles_of_Y(const std::vector<int>& gap, int u) {
    int p = 0;
    for (int g : gap) p += g;
    std::vector<int> next(p);
    int start = 0;
    for (int g : gap) {
        for (int t = 0; t < g; t++) {
            int h = (u - t + g - 1) / g;
            next[start + t] = (int)(((long long)start + t + (long long)h * g) % p);
        }
        start += g;
    }
    std::vector<char> seen(p, 0);
    int cycles = 0;
    for (int x0 = 0; x0 < p; x0++) {
        if (seen[x0]) continue;
        cycles++;
        for (int x = x0; !seen[x]; x = next[x]) seen[x] = 1;
    }
    return cycles;
}

// The points for gaps g_1, ..., g_q in the order of the levels: a_k = a_(k-1) - g_k, a_0 = 0
// (the last gap closes the circle). Y takes the gaps in the order they lie on the circle,
// which is the reverse.
static std::vector<int> points_of_gaps(const std::vector<int>& gap, int p) {
    int q = (int)gap.size();
    std::vector<int> a(q, 0);
    for (int k = 1; k < q; k++) a[k] = ((a[k - 1] - gap[k - 1]) % p + p) % p;
    return a;
}

static int check(int cases, unsigned seed) {
    std::mt19937 rng(seed);
    int differences = 0, done = 0;
    while (done < cases) {
        int q = 3 + 2 * (int)(rng() % 3), p = 101 + (int)(rng() % 400);
        std::vector<int> cut(q - 1);
        for (int& c : cut) c = 1 + (int)(rng() % (p - 1));
        std::sort(cut.begin(), cut.end());
        std::vector<int> gap;
        bool ok = true;
        for (int i = 0, last = 0; i < q; i++) {
            int end = i < q - 1 ? cut[i] : p;
            if (end == last) ok = false;
            gap.push_back(end - last);
            last = end;
        }
        int widest = *std::max_element(gap.begin(), gap.end());
        if (!ok || widest > (p - 1) / 2) continue;
        int u = widest + (int)(rng() % ((p - 1) / 2 - widest + 1));
        // Read upwards from a_(q-1), the gaps lie on the circle as g_(q-1), ..., g_1, and the
        // last one of `gap` closes it.
        std::vector<int> onCircle(gap.rbegin() + 1, gap.rend());
        onCircle.push_back(gap.back());
        if (loops_of_walk(p, points_of_gaps(gap, p), u) != cycles_of_Y(onCircle, u)) differences++;
        done++;
    }
    printf("%d cases, %d differences\n", cases, differences);
    return differences ? 1 : 0;
}

static int sample(int q, int shapes, int reps, double noise, unsigned seed) {
    std::mt19937 rng(seed);
    std::uniform_real_distribution<double> unit(0, 1);
    std::vector<int> primes;
    for (int n = 3000; n < 6000; n++)
        if (is_prime(n)) primes.push_back(n);
    std::vector<std::pair<double, std::string>> rows;
    double total = 0;
    while ((int)rows.size() < shapes) {
        std::vector<double> at(q, 0.0);
        for (int k = 1; k < q; k++) at[k] = unit(rng);
        std::vector<double> sorted = at;
        std::sort(sorted.begin(), sorted.end());
        double widest = 1 - sorted[q - 1];
        for (int i = 1; i < q; i++) widest = std::max(widest, sorted[i] - sorted[i - 1]);
        if (widest > 0.47) continue;
        double share = widest + 0.01 + unit(rng) * (0.49 - widest - 0.01);
        int one = 0, tried = 0;
        long sum = 0;
        for (int rep = 0; rep < reps; rep++) {
            int p = primes[rng() % primes.size()];
            std::vector<int> a(q, 0);
            for (int k = 1; k < q; k++) {
                long long v = llround((at[k] + (unit(rng) * 2 - 1) * noise) * p);
                a[k] = (int)((v % p + p) % p);
            }
            int u = (int)llround((share + (unit(rng) * 2 - 1) * noise) * p);
            u = std::min(u, (p - 1) / 2);
            std::vector<int> s = a;
            std::sort(s.begin(), s.end());
            bool ok = p - s[q - 1] + s[0] <= u;
            for (int i = 1; i < q; i++) ok = ok && s[i] != s[i - 1] && s[i] - s[i - 1] <= u;
            if (!ok) continue;
            int loops = loops_of_walk(p, a, u);
            tried++;
            sum += loops;
            if (loops == 1) one++;
        }
        if (2 * tried < reps) continue;
        char line[400];
        int n = snprintf(line, sizeof line, "one loop in %d of %d, %.1f loops on average, u/p = %.3f, points",
                         one, tried, (double)sum / tried, share);
        for (int k = 0; k < q; k++) n += snprintf(line + n, sizeof line - n, " %.3f", at[k]);
        rows.push_back({(double)one / tried, line});
        total += (double)one / tried;
    }
    std::sort(rows.begin(), rows.end());
    for (int i = 0; i < 5 && i < (int)rows.size(); i++) printf("%s\n", rows[rows.size() - 1 - i].second.c_str());
    printf("q = %d: %d placements, share of one loop %.3f\n", q, shapes, total / rows.size());
    return 0;
}

static int fit(int q, int freeGaps, int cases, unsigned seed) {
    std::mt19937 rng(seed);
    const int values[] = {60, 120, 180, 240, 360, 420};
    int one = 0, done = 0;
    while (done < cases) {
        int u = values[rng() % 6];
        std::vector<int> divisors;
        for (int d = 1; d <= u; d++)
            if (u % d == 0) divisors.push_back(d);
        std::vector<int> gap;
        for (int k = 0; k < q; k++)
            gap.push_back(k < freeGaps ? 1 + (int)(rng() % u) : divisors[rng() % divisors.size()]);
        std::shuffle(gap.begin(), gap.end(), rng);
        int p = 0;
        for (int g : gap) p += g;
        if (!is_prime(p) || 2 * u > p - 1) continue;
        done++;
        if (cycles_of_Y(gap, u) == 1) one++;
    }
    printf("q = %d, %d gaps out of fit: one loop in %d of %d\n", q, freeGaps, one, cases);
    return 0;
}

int main(int argc, char** argv) {
    std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "check") return check(argc > 2 ? atoi(argv[2]) : 2000, argc > 3 ? atoi(argv[3]) : 1);
    if (mode == "sample" && argc >= 5)
        return sample(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), argc > 5 ? atof(argv[5]) : 0.004,
                      argc > 6 ? atoi(argv[6]) : 1);
    if (mode == "fit" && argc >= 5)
        return fit(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), argc > 5 ? atoi(argv[5]) : 1);
    fprintf(stderr, "usage: fair_pq_placements check [CASES [SEED]] | sample Q SHAPES REPS [NOISE [SEED]] | "
                    "fit Q FREE CASES [SEED]\n");
    return 2;
}
