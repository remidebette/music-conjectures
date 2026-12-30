/* Eight neighbours on a note clock: a search for squares that give four Hamilton cycles.
 *
 * Input lines: id n a b c d. The edges start with one colour for each of the four steps. A square
 * v, v + p, v + p + q, v + q has two edges of the step p and two of the step q; it exchanges their
 * two colours, and each edge is in one square at most. The search takes random squares and keeps
 * those that do not raise the number of tours. Output lines: id, the number of squares, and for
 * each square v and the numbers (0 to 3) of p and q; or the id and -1 if nothing was found.
 *
 * Usage: alspach_note_clocks TRIES < input. The shortest list of the first 60000 tries is
 * kept, or else the first one found.
 * Compile: cc -O2 (elan's leanc does too). Used by alspach_note_clocks.py.
 */
#include <stdio.h>
#include <stdlib.h>

typedef unsigned long long u64;
#define MAX 128
static u64 state;
static int n, step[4], to[MAX][4], nb[4][MAX][2], best[4 * MAX][3], cur[4 * MAX][3];
static char used[4][MAX];

static unsigned pick(unsigned m) {
  state ^= state << 13; state ^= state >> 7; state ^= state << 17;
  return (unsigned)((state >> 20) % m);
}

/* the number of tours of a colour */
static int tours(int c) {
  static int seen[MAX], mark;
  int count = 0;
  mark++;
  for (int v = 0; v < n; v++) {
    if (seen[v] == mark) continue;
    int prev = nb[c][v][1], u = v;
    count++;
    while (seen[u] != mark) {
      int w = nb[c][u][0] == prev ? nb[c][u][1] : nb[c][u][0];
      seen[u] = mark; prev = u; u = w;
    }
  }
  return count;
}

static void change(int c, int v, int prev, int next) {
  if (nb[c][v][0] == prev) nb[c][v][0] = next; else nb[c][v][1] = next;
}

/* exchanges the edges x-y, z-w of the colour i with the edges x-z, y-w of the colour j */
static void swap(int i, int j, int x, int y, int z, int w) {
  change(i, x, y, -2); change(i, y, x, -3); change(i, z, w, -2); change(i, w, z, -3);
  change(j, x, z, -2); change(j, z, x, -3); change(j, y, w, -2); change(j, w, y, -3);
  change(i, x, -2, z); change(i, z, -2, x); change(i, y, -3, w); change(i, w, -3, y);
  change(j, x, -2, y); change(j, y, -2, x); change(j, z, -3, w); change(j, w, -3, z);
}

int main(int argc, char **argv) {
  int tries = argc > 1 ? atoi(argv[1]) : 100, id;
  while (scanf("%d %d %d %d %d %d", &id, &n, step, step + 1, step + 2, step + 3) == 6) {
    int found = -1;
    state = 88172645463325252ULL ^ (u64)(id + 1) * 0x9E3779B97F4A7C15ULL;
    for (int v = 0; v < n; v++) for (int k = 0; k < 4; k++) to[v][k] = (v + step[k]) % n;
    for (int t = 0; t < tries && (found < 0 || t < 60000); t++) {
      int c[4], total = 0, m = 0;
      for (int k = 0; k < 4; k++) {
        for (int v = 0; v < n; v++) {
          nb[k][v][0] = to[v][k]; nb[k][to[v][k]][1] = v; used[k][v] = 0;
        }
        total += c[k] = tours(k);
      }
      for (int it = 0; it < 60 * n && total > 4; it++) {
        int x = pick(n), i = pick(4), j = pick(3);
        if (j >= i) j++;
        int y = to[x][i], z = to[x][j], w = to[y][j];
        if (used[i][x] || used[i][z] || used[j][x] || used[j][y]) continue;
        swap(i, j, x, y, z, w);
        int ci = tours(i), cj = tours(j), sum = total - c[i] - c[j] + ci + cj;
        if (sum < total || (sum == total && pick(4) == 0)) {
          total = sum; c[i] = ci; c[j] = cj;
          used[i][x] = used[i][z] = used[j][x] = used[j][y] = 1;
          cur[m][0] = x; cur[m][1] = i; cur[m][2] = j; m++;
        } else {
          swap(i, j, x, z, y, w); /* back: the colour i has x-z, y-w now */
        }
      }
      if (total == 4 && (found < 0 || m < found)) {
        found = m;
        for (int q = 0; q < m; q++) for (int k = 0; k < 3; k++) best[q][k] = cur[q][k];
      }
    }
    printf("%d %d", id, found);
    for (int q = 0; q < found; q++) printf(" %d %d %d", best[q][0], best[q][1], best[q][2]);
    printf("\n");
  }
  return 0;
}
