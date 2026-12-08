# Two-Term vs. Three-Term Balanced-Trace Separation in a Valid Linearly Independent $\langle 3,3,3 \rangle$ Matrix Multiplication Scheme (Lean 4.35.0)

Zero-Mathlib, module-system Lean `v4.35.0` formalization submitted to the Palomar Registry.

## 1. Research Context & Motivation

Following AlphaEvolve's discovery of a rank-32 bilinear algorithm for $\langle 2,4,5 \rangle$ over $\mathbb{Z}[1/2]$ (Novikov et al., 2025), Moran, Schwartz, and Yuan (ISSAC 2026, `arXiv:2602.13171`) introduced single-term trace invariants of $M_r = U_r V_r W_r$ to obstruct integrality in de Groote orbits, and Pullagurla (November 2026, `doi:10.5281/zenodo.24561737`) independently verified the 2-adic obstruction on AlphaEvolve's $\langle 2,4,5 \rangle$ scheme using 2-term crossed trace invariants $(T_1, T_2, T_3)$ while leaving open a complete characterization of de Groote $\mathbb{Z}$- and $\mathbb{Z}_p$-integrality.

A natural question is whether single-term MSY matrices and 2-term balanced trace invariants already capture all 2-adic balanced-trace obstructions on valid, linearly independent matrix multiplication decompositions. This repository formally proves that they do **not**: there exists a valid, linearly independent rank-30 decomposition of $\langle 3,3,3 \rangle$ over $\mathbb{Z}[1/2]$ for which every 1-term MSY matrix and every 2-term balanced trace invariant (both connected Pullagurla $T_1, T_2, T_3$ and disconnected products) is an integer, while a 3-term balanced trace product equals $1/8$.

## 2. Exact Compared Formal Statement (`MSYIntegrality/Challenge.lean`)

The single declaration compared by `comparator.json` is **`MSYIntegrality.irredundant_333_two_vs_three_term_separation`**, which asserts the existence of `S : ScaledScheme 3 3 3 30` with:

1. `S.D = 2` (exact integer-scaled representation over $\mathbb{Z}[1/2]$);
2. `brentHolds S` — all $3^6 = 729$ Brent tensor equations hold for $\langle 3,3,3 \rangle$;
3. `strictlyIrredundantByTriangularPivots S` — **$\mathbb{Q}$-linear independence** of the 30 rank-1 tensor summands $U_r \otimes V_r \otimes W_r$, certified by a $30 \times 30$ upper-triangular coordinate pivot submatrix with nonzero diagonal;
4. `allSingleMSYIntegral S` — every entry of every single-term MSY matrix $M_r = U_r V_r W_r$ is divisible by $D^3 = 8$;
5. `allTwoTermIntegral S` — all 2-term connected crossed invariants (`pullagurlaT1`, `pullagurlaT2`, `pullagurlaT3`) and all 2-term disconnected balanced trace products are divisible by $D^6 = 64$;
6. `∃ r0 r1 r2 : Fin 30, tr3Scaled S r0 r0 r2 * tr3Scaled S r1 r1 r0 * tr3Scaled S r2 r2 r1 = 64` (i.e., $64 / D^9 = 1/8 \notin \mathbb{Z}_{(2)}$).

## 3. Separate Informal Mathematical Consequences & Scope Notes

*(These remarks explain consequences outside the compared Lean type.)*

- **Orbit Obstruction Consequence:** Because balanced trace products such as $\operatorname{tr}(U_{r_0} V_{r_0} W_{r_2}) \operatorname{tr}(U_{r_1} V_{r_1} W_{r_0}) \operatorname{tr}(U_{r_2} V_{r_2} W_{r_1})$ are invariant under de Groote actions and evaluate to elements of $\mathbb{Z}_{(2)}$ on any $\mathbb{Z}_{(2)}$-integral representative, the value $1/8$ implies that this valid decomposition has no $\mathbb{Z}_{(2)}$-integral representative in its de Groote orbit even though all 1-term and 2-term balanced trace invariants are integers. De Groote invariance itself is a standard algebraic consequence rather than part of the compared Lean statement.
- **Linear Independence vs. No-Mergeable-Pairs:** `strictlyIrredundantByTriangularPivots` formally certifies $\mathbb{Q}$-linear independence of the 30 summands. Linear independence alone does not algebraically forbid two summands from sharing two proportional factor lines ($u \otimes v \otimes w_1$ and $u \otimes v \otimes w_2$); no separate no-mergeable-pairs predicate is claimed as part of the compared Lean theorem.

## 4. Informal Proof Account (`MSYIntegrality/Solution.lean`)

Inside `Solution.lean`, `irr333Witness` keeps 21 of the 27 standard basis summands of $\langle 3,3,3 \rangle$ untouched (`untouched21`) and replaces the remaining 6 summands with 9 linearly independent rank-1 terms (`r = 21..29`) whose factor denominators create a 3-cycle balanced trace product of $64 / 2^9 = 1/8$ on `(21, 24, 27)` while keeping all 30 single-term MSY matrices and all 2-term invariants integral. All five conjuncts are discharged by kernel `decide` (depending only on `propext`), using the explicit upper-triangular pivot selector `irr333Pivots`.

## 5. Verification & Reproducibility

- Independent C++17 (`verifiers/verify_msy.cpp`, `-Wall -Wextra -Werror`) and Python `fractions.Fraction` (`verifiers/verify_msy_py.py`) exact verifiers confirm `drift == 0` on `data/irr333_valid_fmm.txt` (`brent_errors = 0`, `all_M_integer = true`, `t1/t2/t3/disc2_neg_v2 = 0`).
- Built on `leanprover/lean4:v4.35.0` using Lean's `module` system, zero Mathlib dependencies, zero `sorry` in `Solution.lean`, zero `native_decide`, exact `Challenge`/`Solution` kernel `Expr` equality, `#print axioms` equal to `[propext]`, `lean --trust=0`, `leanchecker`, and `leanchecker --paranoid`.
- Licensed under the MIT License (`LICENSE`).
