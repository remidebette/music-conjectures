// Arithmetic shared by the fair_pq_*.cpp programs (notes/problems/gillibert-fair-traversal.md,
// "Groups of order pq"): powers modulo p, primes, an element r of order q modulo p, and the
// pieces of a graph kept as a forest of parents.
#pragma once

#include <vector>

// b^e modulo m, for any m below 2^63.
static inline long long power(long long b, long long e, long long m) {
    unsigned long long x = 1, y = (unsigned long long)(b % m);
    while (e) {
        if (e & 1) x = (unsigned long long)((unsigned __int128)x * y % (unsigned long long)m);
        y = (unsigned long long)((unsigned __int128)y * y % (unsigned long long)m);
        e >>= 1;
    }
    return (long long)x;
}

static inline bool is_prime(long long n) {
    if (n < 2) return false;
    for (long long d = 2; d * d <= n; d++)
        if (n % d == 0) return false;
    return true;
}

// An element of order q modulo the prime p = 1 mod q: g^((p - 1)/q) for the least g >= 2 that
// does not give 1.
static inline long long element_of_order(long long p, long long q) {
    long long r = 1;
    for (long long g = 2; r == 1; g++) r = power(g, (p - 1) / q, p);
    return r;
}

// The least r > 1 with r^q = 1 modulo p.
static inline long long least_of_order(long long p, long long q) {
    long long r0 = element_of_order(p, q), r = r0, least = r0;
    for (long long j = 2; j < q; j++) {
        r = (long long)((unsigned __int128)r * r0 % (unsigned long long)p);
        if (r < least) least = r;
    }
    return least;
}

// The representative of the piece of x; parent[x] == x at a representative.
static inline int root(std::vector<int>& parent, int x) {
    while (parent[x] != x) x = parent[x] = parent[parent[x]];
    return x;
}
