/* All cuts of Z/p into towers, for the step sizes 1/r, 1, r
   (notes/problems/gillibert-large-p.md, "Between the tables and the bound").

   g++ -O2 -std=c++17 -o fair_pq_towers_scan scripts/fair_pq_towers_scan.cpp
   ./fair_pq_towers_scan P R M        e.g. 245411 22 520 (about 12 minutes)

   A cut takes two of the three step sizes, the residues i x + k y with i < A and k < C (the base),
   and above each of them the residues that follow it, by the third step size, up to the next residue
   of the base. The residues of the base with the same next one, counted from them, are cut into
   rectangles, the largest first as in towers() of scripts/fair_pq_bricks.py; a rectangle with its
   tower is a box. For each of the three choices of the third step size the program goes through
   every base with A, C <= M and prints the largest value, over the cuts, of the shortest side of a
   box. It also prints the size of the shortest relation i/r + j + k r = 0 modulo P. */
#include <algorithm>
#include <array>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef long long ll;
typedef __int128 L;

ll p;
ll mul(ll a, ll b) { return (ll)((L)a * b % p); }
ll power(ll b, ll e) {
    ll r = 1;
    for (b %= p; e; e >>= 1, b = mul(b, b))
        if (e & 1) r = mul(r, b);
    return r;
}

/* The shortest side of the cut with the base i x + k y, or some side shorter than need. */
int shortest_side(ll x, ll y, int A, int C, int need) {
    int n = A * C;
    vector<pair<ll, int>> order;
    order.reserve(n);
    for (int i = 0; i < A; i++) {
        ll v = mul(i, x);
        for (int k = 0; k < C; k++, v = (v + y) % p) order.push_back({v, i * C + k});
    }
    sort(order.begin(), order.end());
    vector<array<int, 3>> label(n);
    int best = INT_MAX;
    for (int t = 0; t < n; t++) {
        int u = order[t].second, v = order[(t + 1) % n].second;
        ll gap = order[(t + 1) % n].first - order[t].first + (t == n - 1 ? p : 0);
        if (gap < need) return (int)gap;
        best = (int)min<ll>(best, gap);
        label[u] = {(int)gap, v / C - u / C, v % C - u % C};
    }
    vector<char> done(n, 0);
    for (int i = 0; i < A; i++)
        for (int k = 0; k < C; k++) {
            if (done[i * C + k]) continue;
            auto t = label[i * C + k];
            auto same = [&](int a, int c) { return a < A && c < C && !done[a * C + c] && label[a * C + c] == t; };
            int sideA = 0, sideC = 0;
            for (int first = 0; first < 2; first++) {
                int a = 1, c = 1;
                for (int l : {first, 1 - first})
                    for (;;) {
                        bool all = true;
                        for (int v = 0; all && v < (l == 0 ? c : a); v++)
                            all = l == 0 ? same(i + a, k + v) : same(i + v, k + c);
                        if (!all) break;
                        (l == 0 ? a : c)++;
                    }
                if (a * c > sideA * sideC) sideA = a, sideC = c;
            }
            best = min(best, min(sideA, sideC));
            if (best < need) return best;
            for (int a = 0; a < sideA; a++)
                for (int c = 0; c < sideC; c++) done[(i + a) * C + k + c] = 1;
        }
    return best;
}

int main(int argc, char **argv) {
    p = atoll(argv[1]);
    ll r = atoll(argv[2]), size[3] = {power(r, p - 2), 1, r};
    int M = atoi(argv[3]), relation = 0;
    for (int D = 1; !relation; D++)  // i = -(j r + k r^2) is the only choice for j and k
        for (int j = -D; j <= D && !relation; j++)
            for (int k = 0; k <= D && !relation; k++) {
                ll i = (p - (mul((j % p + p) % p, r) + mul(k, mul(r, r))) % p) % p;
                if (i > p / 2) i -= p;
                if (max({llabs(i), (ll)abs(j), (ll)k}) == D) relation = D;
            }
    printf("p = %lld, r = %lld: shortest relation of size %d\n", p, r, relation);
    for (int d = 0; d < 3; d++) {
        ll inv = power(size[d], p - 2), x = mul(size[(d + 1) % 3], inv), y = mul(size[(d + 2) % 3], inv);
        int best = 0, bestA = 0, bestC = 0;
        for (int A = 2; A <= M; A++)
            for (int C = 2; C <= M && (ll)A * C * max(4, best + 1) <= p; C++) {
                int s = shortest_side(x, y, A, C, best + 1);
                if (s > best) best = s, bestA = A, bestC = C;
            }
        printf("towers along the direction %d: shortest side at most %d (base %d x %d)\n", d, best, bestA, bestC);
    }
}
