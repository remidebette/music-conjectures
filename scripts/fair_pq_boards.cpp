/* The 4 x 5 board (notes/problems/gillibert-fair-traversal.md, "Many steps in N").

   g++ -O2 -std=c++17 -o fair_pq_boards scripts/fair_pq_boards.cpp && ./fair_pq_boards

   A board is 4 x 5 cosets crossed straight by 5 rows (steps n at a level k) and 4 columns (steps n at
   the level k + 1). A switching is a non-empty set of cells whose cells in each row and each column are
   cut into pairs of neighbours: the step n of each pair is dropped and the step c between the two levels
   is added at each cell of the set. The program lists the switchings that close no loop inside the
   board, as pairings of the 18 ends of the rows and columns, and tests that for every way of joining
   these ends outside that makes one loop with the straight rows and columns (8! 2^8 = 10321920 ways)
   some switching gives one loop again. */
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;

const int W = 4, H = 5;
using Pairing = array<int, 18>;  // rows y: ends 2y, 2y + 1; columns x: ends 10 + 2x, 11 + 2x

/* The first cells of the pairs of a set of n cells in a line; {-1} if it cannot be cut into pairs. */
vector<int> pairs(int set, int n) {
  vector<int> first;
  for (int i = 0; i < n; i++)
    if (set >> i & 1) {
      if (i + 1 == n || !(set >> (i + 1) & 1)) return {-1};
      first.push_back(i++);
    }
  return first;
}

bool has(const vector<int>& v, int x) { return find(v.begin(), v.end(), x) != v.end(); }

/* The pairing of the ends made inside the board by the set S of cells x + 4y; false if S is not a
   switching or closes a loop. */
bool pairing(int S, Pairing& t) {
  vector<int> row[H], column[W];
  for (int y = 0; y < H; y++)
    if (has(row[y] = pairs(S >> (W * y) & 15, W), -1)) return false;
  for (int x = 0; x < W; x++) {
    int set = 0;
    for (int y = 0; y < H; y++) set |= (S >> (x + W * y) & 1) << y;
    if (has(column[x] = pairs(set, H), -1)) return false;
  }
  // vertices: cell at the first level, 20 + cell at the second, 40 + end
  vector<vector<int>> near(58);
  auto join = [&](int a, int b) { near[a].push_back(b), near[b].push_back(a); };
  for (int y = 0; y < H; y++) {
    join(40 + 2 * y, W * y), join(41 + 2 * y, W * y + W - 1);
    for (int x = 0; x + 1 < W; x++)
      if (!has(row[y], x)) join(W * y + x, W * y + x + 1);
  }
  for (int x = 0; x < W; x++) {
    join(50 + 2 * x, 20 + x), join(51 + 2 * x, 20 + x + W * (H - 1));
    for (int y = 0; y + 1 < H; y++)
      if (!has(column[x], y)) join(20 + x + W * y, 20 + x + W * (y + 1));
  }
  for (int cell = 0; cell < W * H; cell++)
    if (S >> cell & 1) join(cell, 20 + cell);
  int seen = 0;
  for (int e = 0; e < 18; e++) {
    int before = 40 + e, at = near[before][0];
    while (at < 40) {
      int to = near[at][0] != before ? near[at][0] : near[at][1];
      before = at, at = to, seen++;
    }
    t[e] = at - 40;
  }
  return seen == 80;  // each of the 40 vertices, from both ends of its strand
}

int main() {
  vector<Pairing> switchings;
  Pairing t;
  for (int S = 1; S < 1 << (W * H); S++)
    if (pairing(S, t)) switchings.push_back(t);
  sort(switchings.begin(), switchings.end());
  switchings.erase(unique(switchings.begin(), switchings.end()), switchings.end());
  int turn[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  long all = 0, failing = 0;
  do
    for (int way = 0; way < 256; way++, all++) {
      Pairing out;
      int last = 1;
      for (int i = 0; i < 8; i++) {
        int in = 2 * turn[i] + (way >> i & 1);
        out[last] = in, out[in] = last, last = in ^ 1;
      }
      out[last] = 0, out[0] = last;
      bool good = false;
      for (auto& s : switchings) {
        int e = 0, n = 0;
        do e = out[s[e]], n++;
        while (e != 0);
        if (n == 9) { good = true; break; }
      }
      failing += !good;
    }
  while (next_permutation(turn, turn + 8));
  printf("%zu switchings, %ld outside pairings, %ld without a switching to one loop\n",
         switchings.size(), all, failing);
  return failing != 0;
}
