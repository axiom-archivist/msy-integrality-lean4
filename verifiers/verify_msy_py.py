#!/usr/bin/env python3
"""Independent zero-shared-code exact rational verifier for FMM de Groote integrality."""
import json
import sys
from fractions import Fraction
from pathlib import Path


def load_scheme_txt(path: Path):
    tokens = Path(path).read_text().split()
    it = iter(tokens)
    n, m, p, R, D = int(next(it)), int(next(it)), int(next(it)), int(next(it)), int(next(it))
    scale = Fraction(1, D)
    terms = []
    for _ in range(R):
        U = [[Fraction(int(next(it))) * scale for _ in range(m)] for _ in range(n)]
        V = [[Fraction(int(next(it))) * scale for _ in range(p)] for _ in range(m)]
        W = [[Fraction(int(next(it))) * scale for _ in range(n)] for _ in range(p)]
        terms.append((U, V, W))
    return n, m, p, R, D, terms


def mm(A, B):
    a, b, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(b)) for j in range(c)] for i in range(a)]


def tr(M):
    return sum(M[i][i] for i in range(len(M)))


def v2_frac(q: Fraction):
    if q == 0:
        return 999999
    num, den = abs(q.numerator), q.denominator
    v = 0
    while num % 2 == 0:
        num //= 2
        v += 1
    while den % 2 == 0:
        den //= 2
        v -= 1
    return v


def analyze_scheme_py(path: Path):
    n, m, p, R, D, terms = load_scheme_txt(path)
    brent_errors = 0
    for i1 in range(n):
        for j1 in range(m):
            for j2 in range(m):
                for k2 in range(p):
                    for k3 in range(p):
                        for i3 in range(n):
                            lhs = sum(U[i1][j1] * V[j2][k2] * W[k3][i3] for U, V, W in terms)
                            rhs = Fraction(1) if (j1 == j2 and k2 == k3 and i3 == i1) else Fraction(0)
                            if lhs != rhs:
                                brent_errors += 1

    all_M_integer = True
    for U, V, W in terms:
        M = mm(mm(U, V), W)
        for row in M:
            for x in row:
                if x.denominator != 1:
                    all_M_integer = False

    tr3 = {}
    for a in range(R):
        for b in range(R):
            UV = mm(terms[a][0], terms[b][1])
            for c in range(R):
                W = terms[c][2]
                tr3[(a, b, c)] = sum(UV[i][k] * W[k][i] for i in range(n) for k in range(p))

    t1_neg = t2_neg = t3_neg = disc2_neg = 0
    best_t1 = (-1, -1, Fraction(0), 0)
    best_d2 = (-1, -1, Fraction(0), 0)
    for r in range(R):
        Ur, Vr, Wr = terms[r]
        for s in range(r + 1, R):
            Us, Vs, Ws = terms[s]
            t1 = tr(mm(mm(mm(Ur, Vr), Ws), mm(mm(Us, Vs), Wr)))
            t2 = tr(mm(mm(mm(Ur, Vs), Wr), mm(mm(Us, Vr), Ws)))
            t3 = tr(mm(mm(mm(Ur, Vs), Ws), mm(mm(Us, Vr), Wr)))
            if v2_frac(t1) < 0:
                t1_neg += 1
                if best_t1[0] == -1 or v2_frac(t1) < best_t1[3]:
                    best_t1 = (r, s, t1, v2_frac(t1))
            if v2_frac(t2) < 0:
                t2_neg += 1
            if v2_frac(t3) < 0:
                t3_neg += 1
            pair_d2 = False
            for b1, b2 in ((r, s), (s, r)):
                for c1, c2 in ((r, s), (s, r)):
                    prod = tr3[(r, b1, c1)] * tr3[(s, b2, c2)]
                    if v2_frac(prod) < 0:
                        pair_d2 = True
                        if best_d2[0] == -1 or v2_frac(prod) < best_d2[3]:
                            best_d2 = (r, s, prod, v2_frac(prod))
            if pair_d2:
                disc2_neg += 1

    return {
        "n": n, "m": m, "p": p, "R": R, "D": D,
        "brent_total": n * m * m * p * p * n,
        "brent_errors": brent_errors,
        "all_M_integer": all_M_integer,
        "total_pairs": R * (R - 1) // 2,
        "t1_neg_v2": t1_neg, "t2_neg_v2": t2_neg, "t3_neg_v2": t3_neg,
        "disc2_neg_v2": disc2_neg,
        "best_t1": [best_t1[0], best_t1[1], f"{best_t1[2].numerator}/{best_t1[2].denominator}"],
        "best_disc2": [best_d2[0], best_d2[1], f"{best_d2[2].numerator}/{best_d2[2].denominator}"],
    }


if __name__ == "__main__":
    for fp in sys.argv[1:]:
        print(json.dumps(analyze_scheme_py(Path(fp))))
