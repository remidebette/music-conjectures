/* Short relations between the step sizes 1/r, 1, r for q = 5
   (notes/problems/gillibert-large-p.md, "Between the tables and the bound").

   g++ -O2 -std=c++17 -o fair_pq_short_relations scripts/fair_pq_short_relations.cpp
   ./fair_pq_short_relations 30 40 60 100

   For each D given, counts the pairs (p, r), p prime and r of order 5 modulo p, for which some
   (i, j, k) other than 0 with |i|, |j|, |k| < D has i/r + j + k r = 0 modulo p. For these pairs a box
   of sides D of the grid of section 1 of the note folds onto itself. Such a p divides the norm of
   i + j x + k x^2 at a fifth root of 1, so the pairs are found by factoring these norms. Prints the
   number of pairs, the largest p, the median p and the sum of the p. */
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
typedef long long ll;
typedef __int128 L;

ll power(ll b, ll e, ll m) {
    L r = 1, x = b % m;
    for (; e; e >>= 1, x = x * x % m)
        if (e & 1) r = r * x % m;
    return (ll)r;
}

int main(int argc, char **argv) {
    for (int arg = 1; arg < argc; arg++) {
        int D = atoi(argv[arg]), top = 9 * D * D + 10;  // a norm is below (3D)^4
        vector<int> primes;
        vector<char> sieve(top + 1, 1);
        for (int a = 2; a <= top; a++)
            if (sieve[a]) {
                primes.push_back(a);
                for (ll b = (ll)a * a; b <= top; b += a) sieve[b] = 0;
            }
        set<pair<ll, ll>> pairs;
        for (int i = -(D - 1); i < D; i++)
            for (int j = -(D - 1); j < D; j++)
                for (int k = 0; k < D; k++) {
                    if (k == 0 && (j < 0 || (j == 0 && i <= 0))) continue;  // one of v, -v
                    if (gcd(gcd(abs(i), abs(j)), k) != 1) continue;
                    // the product of i + j x^t + k x^(2t), t = 1..4, modulo x^5 - 1
                    L c[5] = {1, 0, 0, 0, 0};
                    ll co[3] = {i, j, k};
                    for (int t = 1; t <= 4; t++) {
                        L d[5] = {0, 0, 0, 0, 0};
                        for (int a = 0; a < 5; a++)
                            for (int b = 0; b < 3; b++) d[(a + b * t) % 5] += c[a] * co[b];
                        copy(d, d + 5, c);
                    }
                    if (!(c[1] == c[2] && c[2] == c[3] && c[3] == c[4])) return 1;  // not an integer
                    ll N = (ll)(c[0] - c[1]);
                    if (N < 0) N = -N;
                    vector<ll> ps;
                    for (int q : primes) {
                        if ((ll)q * q > N) break;
                        if (N % q) continue;
                        if (q % 5 == 1) ps.push_back(q);
                        while (N % q == 0) N /= q;
                    }
                    if (N > 1 && N % 5 == 1) ps.push_back(N);
                    for (ll p : ps) {
                        ll r = 1;
                        for (ll g = 2; r == 1; g++) r = power(g, (p - 1) / 5, p);
                        ll x = r;
                        for (int t = 0; t < 4; t++, x = (L)x * r % p)
                            if ((((L)k * x % p * x + (L)j * x + i) % p + p) % p == 0) pairs.insert({p, x});
                    }
                }
        vector<ll> ps;
        long double sum = 0;
        for (auto &a : pairs) ps.push_back(a.first), sum += a.first;
        sort(ps.begin(), ps.end());
        printf("D = %d: %zu pairs (p, r), largest p %lld, median p %lld, sum of p %.2Le\n", D, ps.size(),
               ps.back(), ps[ps.size() / 2], sum);
    }
}
