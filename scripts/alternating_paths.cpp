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
// Three exact searches over every pair 1 <= a < b <= (n - 1)/2:
//   exists LO HI   depth-first, fewest onward moves first: is there an order at all?
//                  Prints the pairs with none; "undecided" counts the pairs that passed the
//                  limit of 4e8 steps.
//   ends LO HI     over sets of dominoes (2^((n-1)/2) of them, so n <= 41 or so): which
//                  residues h are the end of some order? Prints, by number of ends, the number
//                  of pairs, and the pairs with a, b >= 2 and coprime to n together that miss
//                  an end.
//
//   shrink LO HI   is there an order from which a block of m consecutive residues (whole
//                  dominoes, 0 not among them) can be taken out, the residues left, numbered
//                  again in their order, being an alternating order of Z/(n - m) for jumps
//                  ka in {a, n - a} and kb in {b, n - b}? A jump of the order that passes over
//                  the block loses m; one that goes into the block and comes out of it is
//                  replaced by the jump between the residues before and after. Prints the
//                  pairs with no such order, and how many pairs can take out the last domino
//                  of an order alone. Each search stops after 2e6 steps ("undecided").
//
// What it shows, for the sizes run (exists 5 49, ends 7 35, shrink 9 51): an order exists
// exactly when a, b and n have no common factor; when moreover a is not 1, every nonzero
// residue is the end of some order; and for n <= 45 every pair has an order that shrinks to an
// order of a smaller cycle, while five pairs with 47 <= n <= 51 have none (n = 47: jumps 10, 20
// and 13, 21; n = 49: 11, 22 and 15, 19; n = 51: 16, 22). None of this is proved.
//
// Usage:
//   g++ -O2 -std=c++17 -o alternating_paths scripts/alternating_paths.cpp
//   ./alternating_paths exists 5 41     (a few seconds; 43 to 49 take a minute or two)
//   ./alternating_paths ends 7 31
//   ./alternating_paths shrink 9 35     (under a second; 37 to 51 take a minute or two)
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

// The block is the residues first, ..., first + m - 1; `kept` holds the lengths a jump may have
// once the block is out; `only_last` asks that the block be the last domino of the order.
static int first, m;
static bool kept[256], only_last;
static long long budget;

static inline bool in_block(int x) { return x >= first && x < first + m; }
static inline int renumbered(int x) { return x < first ? x : x - m; }

// From the residue x, `outside` being the last residue stood on outside the block.
static bool shrinks(int x, int outside, int done) {
  if (done == H) return true;
  if (--budget < 0) return false;
  for (int i = 0; i < 4; i++) {
    int y = (x + jumps[i]) % n;
    if (y == 0 || seen[domino(y)]) continue;
    if (in_block(y)) {
      if (only_last && done != H - 1) continue;
    } else if (!kept[abs(renumbered(outside) - renumbered(y))]) {
      continue;
    }
    int e = other(y);
    seen[domino(y)] = true;
    if (shrinks(e, in_block(e) ? outside : e, done + 1)) return true;
    seen[domino(y)] = false;
  }
  return false;
}

static void shrink(int lo, int hi) {
  for (n = lo | 1; n <= hi; n += 2) {
    H = (n - 1) / 2;
    int pairs = 0, none = 0, undecided = 0, by_last = 0;
    for (int a = 1; a <= H; a++)
      for (int b = a + 1; b <= H; b++) {
        if (std::gcd(std::gcd(a, b), n) != 1) continue;
        pairs++;
        jumps[0] = a; jumps[1] = n - a; jumps[2] = b; jumps[3] = n - b;
        bool found[2] = {false, false}, cut_short = false;
        for (int pass = 0; pass < 2; pass++) {
          only_last = pass == 0;
          for (m = 2; m <= (only_last ? 2 : n - 5) && !found[pass]; m += 2)
            for (int choice = 0; choice < 4 && !found[pass]; choice++) {
              int ka = jumps[choice & 1], kb = jumps[2 + (choice >> 1)], small = n - m;
              if (ka >= small || kb >= small || ka == kb || ka + kb == small) continue;
              memset(kept, 0, sizeof kept);
              kept[ka] = kept[small - ka] = kept[kb] = kept[small - kb] = true;
              for (first = 1; first + m <= n && !found[pass]; first += 2) {
                memset(seen, 0, sizeof seen);
                budget = 2000000;
                if (shrinks(0, 0, 0)) found[pass] = true;
                else if (budget < 0) cut_short = true;
              }
            }
          if (found[0]) { found[1] = true; break; }
        }
        by_last += found[0];
        if (!found[1]) {
          if (cut_short) undecided++; else none++;
          printf("n=%d a=%d b=%d: %s\n", n, a, b, cut_short ? "undecided" : "no order shrinks");
        }
      }
    printf("n=%d: %d pairs, %d by the last domino alone, %d with no order that shrinks, "
           "%d undecided\n", n, pairs, by_last, none, undecided);
    fflush(stdout);
  }
}

int main(int argc, char** argv) {
  if (argc != 4 || (strcmp(argv[1], "exists") && strcmp(argv[1], "ends") &&
                    strcmp(argv[1], "shrink"))) {
    fprintf(stderr, "usage: alternating_paths exists|ends|shrink LO HI\n");
    return 2;
  }
  int lo = atoi(argv[2]), hi = atoi(argv[3]);
  if (lo < 5 || hi > 63) {
    fprintf(stderr, "sizes from 5 to 63\n");
    return 2;
  }
  if (!strcmp(argv[1], "exists")) exists(lo, hi);
  else if (!strcmp(argv[1], "ends")) ends(lo, hi);
  else shrink(lo, hi);
  return 0;
}
