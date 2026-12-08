#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

using i128 = __int128_t;

static std::string i128_to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    std::string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int v2_i128(i128 x) {
    if (x == 0) return 999999;
    x = i128_abs(x);
    int c = 0;
    while ((x & 1) == 0) {
        x >>= 1;
        ++c;
    }
    return c;
}

struct Scheme {
    int n = 0, m = 0, p = 0, R = 0;
    int64_t D = 1;
    std::vector<std::vector<int64_t>> U, V, W;
};

static bool load_scheme(const std::string& path, Scheme& S) {
    std::ifstream in(path);
    if (!in) return false;
    if (!(in >> S.n >> S.m >> S.p >> S.R >> S.D)) return false;
    S.U.assign(S.R, std::vector<int64_t>(S.n * S.m));
    S.V.assign(S.R, std::vector<int64_t>(S.m * S.p));
    S.W.assign(S.R, std::vector<int64_t>(S.p * S.n));
    for (int r = 0; r < S.R; ++r) {
        for (int idx = 0; idx < S.n * S.m; ++idx) {
            if (!(in >> S.U[r][idx])) return false;
        }
        for (int idx = 0; idx < S.m * S.p; ++idx) {
            if (!(in >> S.V[r][idx])) return false;
        }
        for (int idx = 0; idx < S.p * S.n; ++idx) {
            if (!(in >> S.W[r][idx])) return false;
        }
    }
    return true;
}

static std::vector<i128> mat_mul(const std::vector<i128>& A, int a, int b,
                                 const std::vector<i128>& B, int c) {
    std::vector<i128> C(a * c, 0);
    for (int i = 0; i < a; ++i) {
        for (int k = 0; k < b; ++k) {
            i128 aik = A[i * b + k];
            if (aik == 0) continue;
            for (int j = 0; j < c; ++j) {
                C[i * c + j] += aik * B[k * c + j];
            }
        }
    }
    return C;
}

static std::vector<i128> to_i128(const std::vector<int64_t>& v) {
    std::vector<i128> out(v.size());
    for (size_t i = 0; i < v.size(); ++i) out[i] = static_cast<i128>(v[i]);
    return out;
}

static i128 mat_tr(const std::vector<i128>& M, int n) {
    i128 s = 0;
    for (int i = 0; i < n; ++i) s += M[i * n + i];
    return s;
}

struct Report {
    int64_t brent_errors = 0;
    int64_t brent_total = 0;
    bool all_M_integer = true;
    int t1_neg_v2 = 0, t2_neg_v2 = 0, t3_neg_v2 = 0;
    int disc2_neg_v2 = 0;
    int best_t1_r = -1, best_t1_s = -1;
    i128 best_t1_num = 0, best_t1_den = 1;
    int best_disc2_r = -1, best_disc2_s = -1;
    i128 best_disc2_num = 0, best_disc2_den = 1;
    int total_pairs = 0;
};

static Report analyze_scheme(const Scheme& S) {
    Report rep;
    const i128 D = S.D;
    const i128 D3 = D * D * D;
    const i128 D6 = D3 * D3;
    const int n = S.n, m = S.m, p = S.p, R = S.R;
    rep.brent_total = static_cast<int64_t>(n) * m * m * p * p * n;

    int64_t errs = 0;
    #pragma omp parallel for collapse(2) reduction(+:errs) schedule(static)
    for (int i1 = 0; i1 < n; ++i1) {
        for (int j1 = 0; j1 < m; ++j1) {
            for (int j2 = 0; j2 < m; ++j2) {
                for (int k2 = 0; k2 < p; ++k2) {
                    for (int k3 = 0; k3 < p; ++k3) {
                        for (int i3 = 0; i3 < n; ++i3) {
                            i128 sum = 0;
                            for (int r = 0; r < R; ++r) {
                                int64_t u = S.U[r][i1 * m + j1];
                                if (u == 0) continue;
                                int64_t v = S.V[r][j2 * p + k2];
                                if (v == 0) continue;
                                int64_t w = S.W[r][k3 * n + i3];
                                if (w == 0) continue;
                                sum += static_cast<i128>(u) * static_cast<i128>(v) * static_cast<i128>(w);
                            }
                            i128 rhs = (j1 == j2 && k2 == k3 && i3 == i1) ? D3 : 0;
                            if (sum != rhs) ++errs;
                        }
                    }
                }
            }
        }
    }
    rep.brent_errors = errs;

    std::vector<std::vector<i128>> Ui(R), Vi(R), Wi(R);
    for (int r = 0; r < R; ++r) {
        Ui[r] = to_i128(S.U[r]);
        Vi[r] = to_i128(S.V[r]);
        Wi[r] = to_i128(S.W[r]);
    }

    for (int r = 0; r < R; ++r) {
        auto UV = mat_mul(Ui[r], n, m, Vi[r], p);
        auto M = mat_mul(UV, n, p, Wi[r], n);
        for (i128 x : M) {
            if (x % D3 != 0) rep.all_M_integer = false;
        }
    }

    auto idx3 = [R](int a, int b, int c) { return (a * R + b) * R + c; };
    std::vector<i128> tr3(R * R * R, 0);
    for (int a = 0; a < R; ++a) {
        for (int b = 0; b < R; ++b) {
            auto UV = mat_mul(Ui[a], n, m, Vi[b], p);
            for (int c = 0; c < R; ++c) {
                i128 t = 0;
                for (int i = 0; i < n; ++i) {
                    for (int k = 0; k < p; ++k) {
                        t += UV[i * p + k] * Wi[c][k * n + i];
                    }
                }
                tr3[idx3(a, b, c)] = t;
            }
        }
    }

    int v2_D6 = v2_i128(D6);
    int best_v2_t1 = 0;
    int best_v2_d2 = 0;
    rep.total_pairs = R * (R - 1) / 2;

    for (int r = 0; r < R; ++r) {
        for (int s = r + 1; s < R; ++s) {
            auto UrVr = mat_mul(Ui[r], n, m, Vi[r], p);
            auto UsVs = mat_mul(Ui[s], n, m, Vi[s], p);
            auto UrVs = mat_mul(Ui[r], n, m, Vi[s], p);
            auto UsVr = mat_mul(Ui[s], n, m, Vi[r], p);

            auto P1 = mat_mul(mat_mul(UrVr, n, p, Wi[s], n), n, n,
                              mat_mul(UsVs, n, p, Wi[r], n), n);
            auto P2 = mat_mul(mat_mul(UrVs, n, p, Wi[r], n), n, n,
                              mat_mul(UsVr, n, p, Wi[s], n), n);
            auto P3 = mat_mul(mat_mul(UrVs, n, p, Wi[s], n), n, n,
                              mat_mul(UsVr, n, p, Wi[r], n), n);

            i128 t1 = mat_tr(P1, n);
            i128 t2 = mat_tr(P2, n);
            i128 t3 = mat_tr(P3, n);

            auto check_v2 = [&](i128 val, int& cnt, bool track_t1) {
                if (val == 0) return;
                int v = v2_i128(val) - v2_D6;
                if (v < 0) {
                    ++cnt;
                    if (track_t1 && (rep.best_t1_r == -1 || v < best_v2_t1)) {
                        best_v2_t1 = v;
                        rep.best_t1_r = r;
                        rep.best_t1_s = s;
                        i128 g = i128_gcd(val, D6);
                        rep.best_t1_num = val / g;
                        rep.best_t1_den = D6 / g;
                    }
                }
            };
            check_v2(t1, rep.t1_neg_v2, true);
            check_v2(t2, rep.t2_neg_v2, false);
            check_v2(t3, rep.t3_neg_v2, false);

            bool pair_d2_neg = false;
            int bs[2][2] = {{r, s}, {s, r}};
            int cs[2][2] = {{r, s}, {s, r}};
            for (int ib = 0; ib < 2; ++ib) {
                for (int ic = 0; ic < 2; ++ic) {
                    i128 prod = tr3[idx3(r, bs[ib][0], cs[ic][0])] *
                                tr3[idx3(s, bs[ib][1], cs[ic][1])];
                    if (prod != 0) {
                        int v = v2_i128(prod) - v2_D6;
                        if (v < 0) {
                            pair_d2_neg = true;
                            if (rep.best_disc2_r == -1 || v < best_v2_d2) {
                                best_v2_d2 = v;
                                rep.best_disc2_r = r;
                                rep.best_disc2_s = s;
                                i128 g = i128_gcd(prod, D6);
                                rep.best_disc2_num = prod / g;
                                rep.best_disc2_den = D6 / g;
                            }
                        }
                    }
                }
            }
            if (pair_d2_neg) ++rep.disc2_neg_v2;
        }
    }
    return rep;
}

static int run_audit() {
    Scheme strassen;
    strassen.n = 2; strassen.m = 2; strassen.p = 2; strassen.R = 7; strassen.D = 1;
    strassen.U = {
        {1,0,0,1}, {0,0,1,1}, {1,0,0,0}, {0,0,0,1}, {1,1,0,0}, {-1,0,1,0}, {0,1,0,-1}
    };
    strassen.V = {
        {1,0,0,1}, {1,0,0,0}, {0,1,0,-1}, {-1,0,1,0}, {0,0,0,1}, {1,1,0,0}, {0,0,1,1}
    };
    strassen.W = {
        {1,0,0,1}, {0,1,0,-1}, {0,0,1,1}, {1,1,0,0}, {-1,0,1,0}, {0,0,0,1}, {1,0,0,0}
    };
    Report r_ok = analyze_scheme(strassen);
    if (r_ok.brent_errors != 0 || !r_ok.all_M_integer ||
        r_ok.t1_neg_v2 != 0 || r_ok.t2_neg_v2 != 0 || r_ok.t3_neg_v2 != 0) {
        std::cerr << "[AUDIT FAIL] Strassen positive control failed!\n";
        return 1;
    }
    Scheme tampered = strassen;
    tampered.U[0][0] += 1;
    Report r_bad = analyze_scheme(tampered);
    if (r_bad.brent_errors == 0) {
        std::cerr << "[AUDIT FAIL] Tamper mutation undetected!\n";
        return 1;
    }
    Scheme cyc3;
    cyc3.n = 3; cyc3.m = 3; cyc3.p = 3; cyc3.R = 3; cyc3.D = 2;
    cyc3.U.assign(3, std::vector<int64_t>(9, 0));
    cyc3.V.assign(3, std::vector<int64_t>(9, 0));
    cyc3.W.assign(3, std::vector<int64_t>(9, 0));
    for (int i = 0; i < 3; ++i) {
        cyc3.U[i][i * 3 + i] = 2;
        cyc3.V[i][i * 3 + i] = 2;
        int nxt = (i + 1) % 3;
        cyc3.W[i][nxt * 3 + nxt] = 1;
    }
    Report r_c3 = analyze_scheme(cyc3);
    if (!r_c3.all_M_integer || r_c3.t1_neg_v2 != 0 || r_c3.t2_neg_v2 != 0 ||
        r_c3.t3_neg_v2 != 0 || r_c3.disc2_neg_v2 != 0) {
        std::cerr << "[AUDIT FAIL] 3-cycle control failed!\n";
        return 1;
    }
    std::cout << "AUDIT PASS drift=0 strassen_brent_err=0 tamper_brent_err="
              << r_bad.brent_errors << " cyc3_2term_neg=0\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc >= 2 && std::string(argv[1]) == "--audit") {
        return run_audit();
    }
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " --audit | <scheme.txt>\n";
        return 2;
    }
    Scheme S;
    if (!load_scheme(argv[1], S)) {
        std::cerr << "Failed to load scheme from " << argv[1] << "\n";
        return 2;
    }
    Report r = analyze_scheme(S);
    std::cout << "{"
              << "\"n\":" << S.n << ",\"m\":" << S.m << ",\"p\":" << S.p
              << ",\"R\":" << S.R << ",\"D\":" << S.D
              << ",\"brent_total\":" << r.brent_total
              << ",\"brent_errors\":" << r.brent_errors
              << ",\"all_M_integer\":" << (r.all_M_integer ? "true" : "false")
              << ",\"total_pairs\":" << r.total_pairs
              << ",\"t1_neg_v2\":" << r.t1_neg_v2
              << ",\"t2_neg_v2\":" << r.t2_neg_v2
              << ",\"t3_neg_v2\":" << r.t3_neg_v2
              << ",\"disc2_neg_v2\":" << r.disc2_neg_v2
              << ",\"best_t1\":[" << r.best_t1_r << "," << r.best_t1_s << ",\""
              << i128_to_str(r.best_t1_num) << "/" << i128_to_str(r.best_t1_den) << "\"]"
              << ",\"best_disc2\":[" << r.best_disc2_r << "," << r.best_disc2_s << ",\""
              << i128_to_str(r.best_disc2_num) << "/" << i128_to_str(r.best_disc2_den) << "\"]"
              << "}\n";
    return 0;
}
