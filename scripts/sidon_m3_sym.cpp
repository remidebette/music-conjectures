// Standalone orbit-reduced simulated annealing for Babai-Sos Sidon sets in
//   G = (Z/2)^6 x (Z/3)^6   (n = 46656, sqrt(n) = 216).
//
// Targets:
//   ord21    : (u, v) -> (g21 * u, g7 * v) in F_64 x F_729   (K=5 -> 105, K=5 + {0} -> 106)
//   ord7     : (u, v) -> (g7  * u, g7 * v) in F_64 x F_729   (K=15 -> 105, K=16 -> 112)
//   ord6     : cyclic coordinate shift on both factors        (K=18 -> 108, K=19 -> 114)
//   ord6neg2 : cyclic shift with two negated wrapped trits    (K=18 -> 108)
//
// Build & run:
//   g++ -O3 -std=c++17 scripts/sidon_m3_sym.cpp -o sidon_m3_sym
//   ./sidon_m3_sym                         # runs default suite (30s each)
//   ./sidon_m3_sym --sym ord21 --k 5 --zero --secs 60 --seed 42
//   ./sidon_m3_sym --sym ord7  --k 16 --secs 120 --seed 42
//   ./sidon_m3_sym --sym ord6  --k 18 --secs 120 --seed 42
//
// Any E = 0 solution is independently verified against the full Babai-Sos
// definition on all 46656 group elements, and checked for 1-extensions.

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <vector>

static constexpr int N2 = 64;
static constexpr int N3 = 729;
static constexpr int N = N2 * N3; // 46656

static int add3[N3][N3];

static std::array<int, 6> dec3(int t) {
    std::array<int, 6> r{};
    for (int i = 0; i < 6; ++i) {
        r[i] = t % 3;
        t /= 3;
    }
    return r;
}

static int enc3(const std::array<int, 6>& tr) {
    int r = 0, m = 1;
    for (int i = 0; i < 6; ++i) {
        r += m * tr[i];
        m *= 3;
    }
    return r;
}

static void init_add3() {
    for (int i = 0; i < N3; ++i) {
        auto a = dec3(i);
        for (int j = 0; j < N3; ++j) {
            auto b = dec3(j);
            std::array<int, 6> c{};
            for (int k = 0; k < 6; ++k) c[k] = (a[k] + b[k]) % 3;
            add3[i][j] = enc3(c);
        }
    }
}

static inline int add_g(int x, int y) {
    return ((x & 63) ^ (y & 63)) | (add3[x >> 6][y >> 6] << 6);
}

// F_64 = F_2[x] / (x^6 + x + 1)
static int mul64(int b, int c) {
    int r = 0;
    for (int i = 0; i < 6; ++i) {
        if ((c >> i) & 1) r ^= b;
        b <<= 1;
        if (b & 64) b ^= 0x43;
    }
    return r;
}

// F_729 = F_3[x] / (x^6 + 2 x^2 + 1), so x^6 = x^2 + 2 (mod 3)
static int mul729(int t, const std::array<int, 6>& c) {
    auto a = dec3(t);
    int p[11] = {};
    for (int i = 0; i < 6; ++i) {
        if (a[i]) {
            for (int j = 0; j < 6; ++j) {
                p[i + j] = (p[i + j] + a[i] * c[j]) % 3;
            }
        }
    }
    for (int i = 10; i >= 6; --i) {
        int v = p[i];
        if (v) {
            p[i - 6] = (p[i - 6] + 2 * v) % 3;
            p[i - 4] = (p[i - 4] + v) % 3;
        }
    }
    std::array<int, 6> out{};
    for (int i = 0; i < 6; ++i) out[i] = p[i];
    return enc3(out);
}

static constexpr int G7_2 = 14;
static constexpr int G21_2 = 3;
static constexpr std::array<int, 6> G7_3 = {0, 2, 0, 1, 2, 0};

static int cyc6_2(int b) { return ((b & 31) << 1) | (b >> 5); }
static int cyc6_3(int t) {
    auto a = dec3(t);
    return enc3({a[5], a[0], a[1], a[2], a[3], a[4]});
}
static int cyc6_neg2_3(int t) {
    auto a = dec3(t);
    return enc3({(3 - a[5]) % 3, (3 - a[0]) % 3, a[1], a[2], a[3], a[4]});
}

// Exact Babai-Sos verification: a + b = c + d => {a, b} = {c, d} or (a = b and c = d).
static bool check_sidon_exact(const std::vector<int>& S) {
    std::vector<uint8_t> seen(N, 0), dbl(N, 0);
    for (size_t i = 0; i < S.size(); ++i) {
        int d = add_g(S[i], S[i]);
        if (seen[d]) return false;
        dbl[d] = 1;
        for (size_t j = 0; j < i; ++j) {
            if (S[i] == S[j]) return false;
            int s = add_g(S[i], S[j]);
            if (seen[s] || dbl[s]) return false;
            seen[s] = 1;
        }
    }
    return true;
}

static std::vector<int> find_extensions(const std::vector<int>& S) {
    std::vector<uint8_t> inS(N, 0), seen(N, 0), dbl(N, 0);
    for (size_t i = 0; i < S.size(); ++i) {
        inS[S[i]] = 1;
        dbl[add_g(S[i], S[i])] = 1;
        for (size_t j = 0; j < i; ++j) seen[add_g(S[i], S[j])] = 1;
    }
    std::vector<int> exts;
    for (int x = 0; x < N; ++x) {
        if (inS[x] || seen[add_g(x, x)]) continue;
        bool ok = true;
        for (int y : S) {
            int s = add_g(x, y);
            if (seen[s] || dbl[s]) { ok = false; break; }
        }
        if (ok) exts.push_back(x);
    }
    return exts;
}

struct GoodOrb {
    int orb_id;
    int rep;
    int rep_b;
    int rep_t;
    int dbl_oid;
    std::vector<int> int_oids;
    std::vector<int> elems;
    std::vector<int> elems_b;
    std::vector<int> elems_t;
};

static bool run_sym(const std::string& sym, int K, bool include_zero, double secs, uint64_t seed) {
    int ord_k = 0;
    auto act = [&](int x) -> int {
        int b = x & 63, t = x >> 6;
        if (sym == "ord21")    return mul64(b, G21_2) | (mul729(t, G7_3) << 6);
        if (sym == "ord7")     return mul64(b, G7_2)  | (mul729(t, G7_3) << 6);
        if (sym == "ord6")     return cyc6_2(b)       | (cyc6_3(t) << 6);
        if (sym == "ord6neg2") return cyc6_2(b)       | (cyc6_neg2_3(t) << 6);
        std::cerr << "Unknown symmetry: " << sym << "\n";
        std::exit(1);
    };
    if (sym == "ord21") ord_k = 21;
    else if (sym == "ord7") ord_k = 7;
    else if (sym == "ord6" || sym == "ord6neg2") ord_k = 6;
    else {
        std::cerr << "Unknown symmetry: " << sym << "\n";
        return false;
    }

    // Build orbit decomposition
    std::vector<int> oid(N, -1);
    std::vector<int> orb_sz;
    std::vector<std::vector<int>> orbs;
    for (int x = 0; x < N; ++x) {
        if (oid[x] < 0) {
            int id = static_cast<int>(orbs.size());
            std::vector<int> o;
            int y = x;
            while (oid[y] < 0) {
                oid[y] = id;
                o.push_back(y);
                y = act(y);
            }
            orb_sz.push_back(static_cast<int>(o.size()));
            orbs.push_back(std::move(o));
        }
    }
    const int num_o = static_cast<int>(orbs.size());

    // Filter full-size self-Sidon orbits
    std::vector<GoodOrb> good;
    std::vector<uint8_t> seen_tmp(N, 0), dbl_tmp(N, 0);
    std::vector<int> touched_s, touched_d;
    for (int id = 0; id < num_o; ++id) {
        if (orb_sz[id] != ord_k) continue;
        const auto& o = orbs[id];
        bool ok = true;
        touched_s.clear();
        touched_d.clear();
        for (int i = 0; i < ord_k && ok; ++i) {
            int d = add_g(o[i], o[i]);
            if (seen_tmp[d]) { ok = false; break; }
            if (!dbl_tmp[d]) { dbl_tmp[d] = 1; touched_d.push_back(d); }
            for (int j = 0; j < i; ++j) {
                int s = add_g(o[i], o[j]);
                if (seen_tmp[s] || dbl_tmp[s]) { ok = false; break; }
                seen_tmp[s] = 1;
                touched_s.push_back(s);
            }
        }
        std::vector<int> int_oids;
        if (ok) {
            int_oids.reserve(touched_s.size());
            for (int s : touched_s) int_oids.push_back(oid[s]);
            std::sort(int_oids.begin(), int_oids.end());
            int_oids.erase(std::unique(int_oids.begin(), int_oids.end()), int_oids.end());
        }
        for (int s : touched_s) seen_tmp[s] = 0;
        for (int d : touched_d) dbl_tmp[d] = 0;
        if (!ok) continue;

        GoodOrb g;
        g.orb_id = id;
        g.rep = o[0];
        g.rep_b = o[0] & 63;
        g.rep_t = o[0] >> 6;
        g.dbl_oid = oid[add_g(o[0], o[0])];
        g.int_oids = std::move(int_oids);
        g.elems = o;
        g.elems_b.reserve(ord_k);
        g.elems_t.reserve(ord_k);
        for (int e : o) {
            g.elems_b.push_back(e & 63);
            g.elems_t.push_back(e >> 6);
        }
        good.push_back(std::move(g));
    }

    const int M = static_cast<int>(good.size());
    const int zero_oid = oid[0];
    std::cout << sym << " (ord=" << ord_k << "): orbs=" << num_o
              << ", good=" << M << ", K=" << K
              << (include_zero ? "+{0}" : "")
              << ", target |S|=" << (K * ord_k + (include_zero ? 1 : 0))
              << ", secs=" << secs << std::endl;

    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    std::uniform_int_distribution<int> pickM(0, M - 1);
    std::uniform_int_distribution<int> pickK(0, K - 1);

    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() -> double {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };

    std::vector<int> chosen(K), best_sol(K);
    std::vector<uint8_t> in_set(M, 0);
    std::vector<int> sc(num_o, 0), dc(num_o, 0);

    int best_E = 1'000'000'000;
    uint64_t total_steps = 0;
    int restarts = 0;

    auto is_colliding = [&](int pos) -> bool {
        const auto& g = good[chosen[pos]];
        if (sc[g.dbl_oid]) return true;
        for (int s : g.int_oids) {
            if (dc[s] || sc[s] > 1) return true;
        }
        if (include_zero && (dc[g.orb_id] || sc[g.orb_id] > 1)) return true;
        const int* rt = add3[g.rep_t];
        for (int j = 0; j < K; ++j) {
            if (j == pos) continue;
            const auto& gj = good[chosen[j]];
            for (int t = 0; t < ord_k; ++t) {
                int os = oid[(g.rep_b ^ gj.elems_b[t]) | (rt[gj.elems_t[t]] << 6)];
                if (dc[os] || sc[os] > 1 || orb_sz[os] < ord_k) return true;
            }
        }
        return false;
    };

    const int n_steps = 250000;
    const double T0 = 1.4, T1 = 0.08;
    const double log_ratio = std::log(T1 / T0);

    while (elapsed() < secs) {
        ++restarts;
        std::fill(in_set.begin(), in_set.end(), 0);
        std::fill(sc.begin(), sc.end(), 0);
        std::fill(dc.begin(), dc.end(), 0);

        for (int i = 0; i < K; ++i) {
            int c = pickM(rng);
            while (in_set[c]) c = pickM(rng);
            chosen[i] = c;
            in_set[c] = 1;
        }

        int small_pen = 0;
        if (include_zero) dc[zero_oid] += 1;
        for (int i = 0; i < K; ++i) {
            const auto& gi = good[chosen[i]];
            dc[gi.dbl_oid] += 1;
            for (int s : gi.int_oids) sc[s] += 1;
            if (include_zero) sc[gi.orb_id] += 1;
            const int* rt = add3[gi.rep_t];
            for (int j = 0; j < i; ++j) {
                const auto& gj = good[chosen[j]];
                for (int t = 0; t < ord_k; ++t) {
                    int os = oid[(gi.rep_b ^ gj.elems_b[t]) | (rt[gj.elems_t[t]] << 6)];
                    sc[os] += 1;
                    if (orb_sz[os] < ord_k) ++small_pen;
                }
            }
        }
        int E = small_pen;
        for (int o = 0; o < num_o; ++o) {
            int c = sc[o];
            if (c) {
                if (dc[o]) E += c;
                else if (c > 1) E += c - 1;
            }
        }
        if (E < best_E) { best_E = E; best_sol = chosen; }

        for (int step = 0; step < n_steps && E > 0; ++step) {
            ++total_steps;
            if ((step & 8191) == 0 && elapsed() >= secs) break;
            double T = T0 * std::exp(log_ratio * (static_cast<double>(step) / n_steps));

            int pos = pickK(rng);
            if (E <= 12 && u01(rng) < 0.7) {
                for (int tr = 0; tr < 6; ++tr) {
                    if (is_colliding(pos)) break;
                    pos = pickK(rng);
                }
            }
            int old_c = chosen[pos];
            int new_c = pickM(rng);
            while (in_set[new_c]) new_c = pickM(rng);

            const auto& go = good[old_c];
            const auto& gn = good[new_c];
            const int* rto = add3[go.rep_t];
            const int* rtn = add3[gn.rep_t];

            int dE = 0;
            // Remove old_c
            {
                int pd = dc[go.dbl_oid]--;
                if (pd == 1 && sc[go.dbl_oid]) --dE;
                for (int s : go.int_oids) {
                    int ps = sc[s]--;
                    if (dc[s] || ps > 1) --dE;
                }
                if (include_zero) {
                    int s = go.orb_id;
                    int ps = sc[s]--;
                    if (dc[s] || ps > 1) --dE;
                }
                for (int j = 0; j < K; ++j) {
                    if (j == pos) continue;
                    const auto& gj = good[chosen[j]];
                    for (int t = 0; t < ord_k; ++t) {
                        int os = oid[(go.rep_b ^ gj.elems_b[t]) | (rto[gj.elems_t[t]] << 6)];
                        int ps = sc[os]--;
                        if (dc[os] || ps > 1) --dE;
                        if (orb_sz[os] < ord_k) --dE;
                    }
                }
            }
            // Add new_c
            {
                int pd = dc[gn.dbl_oid]++;
                if (pd == 0 && sc[gn.dbl_oid]) ++dE;
                for (int s : gn.int_oids) {
                    int ps = sc[s]++;
                    if (dc[s] || ps >= 1) ++dE;
                }
                if (include_zero) {
                    int s = gn.orb_id;
                    int ps = sc[s]++;
                    if (dc[s] || ps >= 1) ++dE;
                }
                for (int j = 0; j < K; ++j) {
                    if (j == pos) continue;
                    const auto& gj = good[chosen[j]];
                    for (int t = 0; t < ord_k; ++t) {
                        int os = oid[(gn.rep_b ^ gj.elems_b[t]) | (rtn[gj.elems_t[t]] << 6)];
                        int ps = sc[os]++;
                        if (dc[os] || ps >= 1) ++dE;
                        if (orb_sz[os] < ord_k) ++dE;
                    }
                }
            }

            if (dE <= 0 || u01(rng) < std::exp(-static_cast<double>(dE) / T)) {
                E += dE;
                in_set[old_c] = 0;
                in_set[new_c] = 1;
                chosen[pos] = new_c;
                if (E < best_E) {
                    best_E = E;
                    best_sol = chosen;
                    if (best_E <= 5) {
                        std::cout << "  [" << sym << " K=" << K
                                  << (include_zero ? "+0" : "") << "] best_E=" << best_E
                                  << " (steps=" << total_steps << ", r=" << restarts << ")"
                                  << std::endl;
                    }
                }
            } else {
                // Revert
                dc[gn.dbl_oid]--;
                for (int s : gn.int_oids) sc[s]--;
                if (include_zero) sc[gn.orb_id]--;
                for (int j = 0; j < K; ++j) {
                    if (j == pos) continue;
                    const auto& gj = good[chosen[j]];
                    for (int t = 0; t < ord_k; ++t) {
                        sc[oid[(gn.rep_b ^ gj.elems_b[t]) | (rtn[gj.elems_t[t]] << 6)]]--;
                    }
                }
                dc[go.dbl_oid]++;
                for (int s : go.int_oids) sc[s]++;
                if (include_zero) sc[go.orb_id]++;
                for (int j = 0; j < K; ++j) {
                    if (j == pos) continue;
                    const auto& gj = good[chosen[j]];
                    for (int t = 0; t < ord_k; ++t) {
                        sc[oid[(go.rep_b ^ gj.elems_b[t]) | (rto[gj.elems_t[t]] << 6)]]++;
                    }
                }
            }
        }
        if (best_E == 0) break;
    }

    std::vector<int> S;
    if (include_zero) S.push_back(0);
    for (int c : best_sol) {
        for (int x : good[c].elems) S.push_back(x);
    }
    std::sort(S.begin(), S.end());
    bool ok = (best_E == 0) && check_sidon_exact(S);
    std::cout << "RESULT " << sym << " K=" << K << (include_zero ? "+0" : "")
              << " |S|=" << S.size() << ": best_E=" << best_E
              << ", valid=" << (ok ? "true" : "false")
              << ", steps=" << total_steps << ", restarts=" << restarts << "\n";
    if (ok) {
        std::cout << "  reps:";
        for (int c : best_sol) std::cout << " " << good[c].rep;
        std::cout << "\n";
        auto exts = find_extensions(S);
        std::cout << "  1-extensions: " << exts.size();
        for (size_t i = 0; i < std::min<size_t>(exts.size(), 10); ++i)
            std::cout << " " << exts[i];
        std::cout << "\n";
    }
    return ok;
}

static bool self_test() {
    if (mul64(37, G7_2) != 63 || mul64(37, G21_2) != 44) return false;
    if (mul729(123, G7_3) != 315) return false;
    return true;
}

int main(int argc, char** argv) {
    init_add3();
    if (!self_test()) {
        std::cerr << "Algebra self-test failed!\n";
        return 1;
    }

    if (argc == 1) {
        // Default suite targeting >= 106 on (Z/2)^6 x (Z/3)^6.
        run_sym("ord21", 5, true,  45.0, 101); // 106
        run_sym("ord7",  16, false, 60.0, 202); // 112
        run_sym("ord6",  18, false, 60.0, 303); // 108
        run_sym("ord6neg2", 18, false, 45.0, 404); // 108
        return 0;
    }

    std::string sym = "ord21";
    int K = 5;
    bool include_zero = false;
    double secs = 60.0;
    uint64_t seed = 42;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--sym" && i + 1 < argc) sym = argv[++i];
        else if (a == "--k" && i + 1 < argc) K = std::atoi(argv[++i]);
        else if (a == "--zero") include_zero = true;
        else if (a == "--secs" && i + 1 < argc) secs = std::atof(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = std::strtoull(argv[++i], nullptr, 10);
        else {
            std::cerr << "Usage: " << argv[0]
                      << " [--sym ord21|ord7|ord6|ord6neg2] [--k K] [--zero] [--secs S] [--seed N]\n";
            return 1;
        }
    }
    run_sym(sym, K, include_zero, secs, seed);
    return 0;
}
