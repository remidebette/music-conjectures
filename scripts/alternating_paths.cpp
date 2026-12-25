// Orders of Z/n whose steps are alternately +-1 and one of +-a, +-b: an exact search.
//
// n is odd. The steps +-1 can be taken to pair the nonzero residues as dominoes {1, 2}, {3, 4},
// ..., {n - 2, n - 1} (a translation brings the residue left alone to 0). Read from 0, the order
// is a walk on the dominoes: from the residue x where it stands, jump to y = x +- a or x +- b in
// a domino not yet seen, then step to the other residue of that domino. It is an order of Z/n
// when every domino is seen once; the last residue reached is its end h. With a = t and
// b = 1/t modulo a prime this is the three-step statement of scripts/fair_pq_three_steps.py
// (the problem's note, notes/problems/gillibert-fair-traversal.md).
//
// Two exact searches over every pair 1 <= a < b <= (n - 1)/2:
//   exists LO HI   depth-first, fewest onward moves first: is there an order at all?
//                  Prints the pairs with none; "undecided" counts the pairs that passed the
//                  limit of 4e8 steps.
//   ends LO HI     over sets of dominoes (2^((n-1)/2) of them, so n <= 41 or so): which
//                  residues h are the end of some order? Prints, by number of ends, the number
//                  of pairs, and the pairs with a, b >= 2 and coprime to n together that miss
//                  an end.
//
// What it shows, for the sizes run (exists 5 49, ends 7 35): an order exists exactly when
// a, b and n have no common factor; and when moreover a is not 1, every nonzero residue is the
// end of some order. Neither is proved.
//
// Usage:
//   g++ -O2 -std=c++17 -o alternating_paths scripts/alternating_paths.cpp
//   ./alternating_paths exists 5 41     (a few seconds; 43 to 49 take a minute or two)
//   ./alternating_paths ends 7 31
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

static int n, H, jumps[4];
static unsigned long long steps;
static const unsigned long long LIMIT = 400000000ULL;
static bool seen[256];

static inline int domino(int y) { return (y + 1) / 2; }
static inline int other(int y) { return (y & 1) ? y + 1 : y - 1; }

// From the residue x, with `done` dominoes seen: can the walk be completed?
static bool complete(int x, int done) {
  if (done == H) return true;
  if (++steps > LIMIT) return false;
  int next[4], onward[4], k = 0;
  for (int i = 0; i < 4; i++) {
    int y = (x + jumps[i]) % n;
    if (y == 0 || seen[domino(y)]) continue;
    int e = other(y), count = 0;
    for (int j = 0; j < 4; j++) {
      int z = (e + jumps[j]) % n;
      if (z && !seen[domino(z)] && domino(z) != domino(y)) count++;
    }
    next[k] = y;
    onward[k] = count;
    k++;
  }
  for (int i = 0; i < k; i++)
    for (int j = i + 1; j < k; j++)
      if (onward[j] < onward[i]) {
        std::swap(onward[i], onward[j]);
        std::swap(next[i], next[j]);
      }
  for (int i = 0; i < k; i++) {
    int y = next[i];
    seen[domino(y)] = true;
    if (complete(other(y), done + 1)) return true;
    seen[domino(y)] = false;
    if (steps > LIMIT) return false;
  }
  return false;
}

static void exists(int lo, int hi) {
  for (n = lo | 1; n <= hi; n += 2) {
    H = (n - 1) / 2;
    int pairs = 0, none = 0, undecided = 0, unexpected = 0;
    std::string list;
    for (int a = 1; a <= H; a++)
      for (int b = a + 1; b <= H; b++) {
        pairs++;
        jumps[0] = a, jumps[1] = n - a, jumps[2] = b, jumps[3] = n - b;
        memset(seen, 0, sizeof seen);
        steps = 0;
        if (complete(0, 0)) {
          if (std::gcd(std::gcd(a, b), n) > 1) unexpected++;
          continue;
        }
        if (steps > LIMIT) {
          undecided++;
          continue;
        }
        none++;
        if (std::gcd(std::gcd(a, b), n) == 1) unexpected++;
        list += " (" + std::to_string(a) + "," + std::to_string(b) + ")";
      }
    printf("n=%d: %d pairs, %d with no order, %d undecided, %d against the rule;%s\n", n, pairs,
           none, undecided, unexpected, list.c_str());
    fflush(stdout);
  }
}

static void ends(int lo, int hi) {
  for (n = lo | 1; n <= hi; n += 2) {
    H = (n - 1) / 2;
    std::map<int, int> by_count;
    std::string missing;
    for (int a = 1; a <= H; a++)
      for (int b = a + 1; b <= H; b++) {
        if (std::gcd(std::gcd(a, b), n) > 1) continue;
        jumps[0] = a, jumps[1] = n - a, jumps[2] = b, jumps[3] = n - b;
        // reach[set of dominoes seen] = the residues where a walk through that set can stand
        std::vector<unsigned long long> reach(1u << H, 0ULL);
        for (int i = 0; i < 4; i++) {
          int y = jumps[i];
          reach[1u << (domino(y) - 1)] |= 1ULL << other(y);
        }
        for (unsigned set = 1; set < (1u << H); set++) {
          unsigned long long here = reach[set];
          for (int x = 1; here && x < n; x++) {
            if (!(here >> x & 1)) continue;
            for (int i = 0; i < 4; i++) {
              int y = (x + jumps[i]) % n;
              if (y == 0 || (set >> (domino(y) - 1) & 1)) continue;
              reach[set | 1u << (domino(y) - 1)] |= 1ULL << other(y);
            }
          }
        }
        int count = __builtin_popcountll(reach[(1u << H) - 1]);
        by_count[count]++;
        if (a >= 2 && count < n - 1)
          missing += " (" + std::to_string(a) + "," + std::to_string(b) + ")";
      }
    printf("n=%d: number of ends -> number of pairs:", n);
    for (auto& entry : by_count) printf(" %d:%d", entry.first, entry.second);
    printf("; pairs with a >= 2 that miss an end:%s\n",
           missing.empty() ? " none" : missing.c_str());
    fflush(stdout);
  }
}

int main(int argc, char** argv) {
  if (argc != 4 || (strcmp(argv[1], "exists") && strcmp(argv[1], "ends"))) {
    fprintf(stderr, "usage: alternating_paths exists|ends LO HI\n");
    return 2;
  }
  int lo = atoi(argv[2]), hi = atoi(argv[3]);
  if (lo < 5 || hi > 63) {
    fprintf(stderr, "sizes from 5 to 63\n");
    return 2;
  }
  if (!strcmp(argv[1], "exists")) exists(lo, hi); else ends(lo, hi);
  return 0;
}
