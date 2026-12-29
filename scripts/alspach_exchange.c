/* Exchanges of two colours on cycles of length 4, for scripts/alspach_small_turns.py.

   Each vertex has 6 edges, in 3 colours, 2 of each colour. An exchange on a cycle of length 4 whose edges have
   the colours p, q, p, q in turn keeps this. The search goes on until each colour is one tour or, for a block,
   until each strand leaves at the place where it enters. When colours are wanted on the edges that leave the
   last layer, it reaches them first and then keeps them.

   Standard input: vertices, vertices of a layer, 1 for a block, 1 for wanted colours, 1 to keep the edges that
   leave the last layer, seconds, seed; for each step 1 if it climbs; the end of each edge; the colour of each
   edge; the wanted colours; the number of cycles of length 4 and their edges. The edge of the step i at the
   vertex v has the number i * vertices + v. Standard output: the colours, or "none".

   Computation; Lean checks what comes out. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MOST = 1024 };
static int total, size, block, wanted, kept, up[3], go[3 * MOST], col[3 * MOST], goal[3 * MOST];
static int edge[MOST][6], end[MOST][6], seen[MOST], stamp;
static uint64_t state;

static uint64_t next(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static int top(int e) { return up[e / total] && e % total >= total - size; }

static double cost(int c) {
    int bad = 0, some = 0, met = 0;
    stamp++;
    if (!block) {
        for (int first = 0; first < total; first++) {
            if (seen[first] == stamp) continue;
            int v = first, last = -1;
            bad++;
            do {
                seen[v] = stamp;
                int k = 0;
                while (edge[v][k] == last || col[edge[v][k]] != c) k++;
                last = edge[v][k];
                v = end[v][k];
            } while (v != first);
        }
        return bad - 1;
    }
    for (int i = 0; i < 3; i++) {
        for (int p = total - size; up[i] && p < total; p++) {
            int e = i * total + p, v = go[e], last = e;
            if (col[e] != c) continue;
            some = 1;
            for (;;) {
                if (seen[v] != stamp) met++;
                seen[v] = stamp;
                int k = 0;
                while (edge[v][k] == last || col[edge[v][k]] != c) k++;
                if (top(edge[v][k])) {
                    bad += edge[v][k] != e || v < total - size;
                    break;
                }
                last = edge[v][k];
                v = end[v][k];
            }
        }
    }
    return bad + (total - met) / 2.0 + 5 * !some;
}

static double far(void) {
    int n = 0;
    if (!wanted) return 0;
    for (int i = 0; i < 3; i++)
        for (int p = 0; up[i] && p < size; p++) n += col[i * total + total - size + p] != goal[i * size + p];
    return n / 2.0;
}

static int read_all(int *x, int n) {
    while (n--)
        if (scanf("%d", x++) != 1) return 0;
    return 1;
}

int main(void) {
    double seconds, now[3];
    int count, degree[MOST] = {0};
    if (scanf("%d %d %d %d %d %lf %lu", &total, &size, &block, &wanted, &kept, &seconds, (unsigned long *)&state) != 7
        || total > MOST || !read_all(up, 3) || !read_all(go, 3 * total) || !read_all(col, 3 * total)
        || (wanted && !read_all(goal, 3 * size)) || scanf("%d", &count) != 1) return 1;
    int(*square)[4] = (int(*)[4])malloc(sizeof(int[4]) * count);
    if (!square || !read_all(&square[0][0], 4 * count)) return 1;
    for (int e = 0; e < 3 * total; e++) {
        int v = e % total, w = go[e];
        edge[v][degree[v]] = e, end[v][degree[v]++] = w;
        edge[w][degree[w]] = e, end[w][degree[w]++] = v;
    }
    state = state * 0x9E3779B97F4A7C15u + 1;
    clock_t stop = clock() + (clock_t)(seconds * CLOCKS_PER_SEC);
    /* first the wanted colours alone; then the exchanges leave them */
    double miss = far();
    for (long turn = 0; miss > 0; turn++) {
        if (turn % 4096 == 0 && clock() > stop) {
            puts("none");
            return 0;
        }
        int *s = square[next() % count], p = col[s[0]], q = col[s[1]];
        if (p == q || col[s[2]] != p || col[s[3]] != q) continue;
        col[s[0]] = col[s[2]] = q;
        col[s[1]] = col[s[3]] = p;
        double f = far();
        if (f <= miss || (next() >> 11) * 0x1p-53 < exp((miss - f) / 0.3)) {
            miss = f;
        } else {
            col[s[0]] = col[s[2]] = p;
            col[s[1]] = col[s[3]] = q;
        }
    }
    kept |= wanted;
    for (int c = 0; c < 3; c++) now[c] = cost(c);
    for (long turn = 0; now[0] + now[1] + now[2] > 0; turn++) {
        if (turn % 4096 == 0 && clock() > stop) {
            puts("none");
            return 0;
        }
        int *s = square[next() % count], p = col[s[0]], q = col[s[1]];
        if (p == q || col[s[2]] != p || col[s[3]] != q) continue;
        if (kept && (top(s[0]) || top(s[1]) || top(s[2]) || top(s[3]))) continue;
        col[s[0]] = col[s[2]] = q;
        col[s[1]] = col[s[3]] = p;
        double a = cost(p), b = cost(q), rise = a + b - now[p] - now[q];
        if (rise <= 0 || (next() >> 11) * 0x1p-53 < exp(-rise / 0.8)) {
            now[p] = a, now[q] = b;
        } else {
            col[s[0]] = col[s[2]] = p;
            col[s[1]] = col[s[3]] = q;
        }
    }
    for (int e = 0; e < 3 * total; e++) printf("%d ", col[e]);
    puts("");
    return 0;
}
