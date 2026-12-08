/-
  MSYIntegrality/Challenge.lean
  Zero-Mathlib, module-system Lean 4.35.0 specification of a linearly
  independent valid rank-30 <3,3,3> matrix multiplication decomposition over
  Z[1/2] whose 1-term MSY matrices and all 2-term balanced trace invariants
  (connected T1/T2/T3 and disconnected) are integral, while a 3-term balanced
  trace product equals 64 / 2^9 = 1/8.
-/

module

@[expose] public section

namespace MSYIntegrality

abbrev Mat (n m : Nat) := Fin n → Fin m → Int

def finSum : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

def matMul {n m p : Nat} (A : Mat n m) (B : Mat m p) : Mat n p :=
  fun i k => finSum m (fun j => A i j * B j k)

def matTr {n : Nat} (A : Mat n n) : Int :=
  finSum n (fun i => A i i)


structure ScaledScheme (n m p R : Nat) where
  D : Int
  U : Fin R → Mat n m
  V : Fin R → Mat m p
  W : Fin R → Mat p n

def brentHolds {n m p R : Nat} (S : ScaledScheme n m p R) : Prop :=
  ∀ (i1 : Fin n) (j1 : Fin m) (j2 : Fin m) (k2 : Fin p) (k3 : Fin p) (i3 : Fin n),
    finSum R (fun r => S.U r i1 j1 * S.V r j2 k2 * S.W r k3 i3) =
      if j1 = j2 ∧ k2 = k3 ∧ i3 = i1 then S.D * S.D * S.D else 0

def allSingleMSYIntegral {n m p R : Nat} (S : ScaledScheme n m p R) : Prop :=
  let D3 := S.D * S.D * S.D
  ∀ (r : Fin R) (i j : Fin n),
    (matMul (matMul (S.U r) (S.V r)) (S.W r) i j) % D3 = 0

def pullagurlaT1 {n m p R : Nat} (S : ScaledScheme n m p R) (r s : Fin R) : Int :=
  matTr (matMul (matMul (matMul (S.U r) (S.V r)) (S.W s))
                (matMul (matMul (S.U s) (S.V s)) (S.W r)))

def pullagurlaT2 {n m p R : Nat} (S : ScaledScheme n m p R) (r s : Fin R) : Int :=
  matTr (matMul (matMul (matMul (S.U r) (S.V s)) (S.W r))
                (matMul (matMul (S.U s) (S.V r)) (S.W s)))

def pullagurlaT3 {n m p R : Nat} (S : ScaledScheme n m p R) (r s : Fin R) : Int :=
  matTr (matMul (matMul (matMul (S.U r) (S.V s)) (S.W s))
                (matMul (matMul (S.U s) (S.V r)) (S.W r)))

def tr3Scaled {n m p R : Nat} (S : ScaledScheme n m p R) (a b c : Fin R) : Int :=
  matTr (matMul (matMul (S.U a) (S.V b)) (S.W c))

def allTwoTermIntegral {n m p R : Nat} (S : ScaledScheme n m p R) : Prop :=
  let D6 := S.D * S.D * S.D * S.D * S.D * S.D
  (∀ r s : Fin R,
    pullagurlaT1 S r s % D6 = 0 ∧
    pullagurlaT2 S r s % D6 = 0 ∧
    pullagurlaT3 S r s % D6 = 0) ∧
  (∀ r s : Fin R,
    (tr3Scaled S r r r * tr3Scaled S s s s) % D6 = 0 ∧
    (tr3Scaled S r r s * tr3Scaled S s s r) % D6 = 0 ∧
    (tr3Scaled S r s r * tr3Scaled S s r s) % D6 = 0 ∧
    (tr3Scaled S r s s * tr3Scaled S s r r) % D6 = 0)

def evalTensorCoord {n m p R : Nat} (S : ScaledScheme n m p R) (r : Fin R)
    (coord : Fin n × Fin m × Fin m × Fin p × Fin p × Fin n) : Int :=
  S.U r coord.1 coord.2.1 *
  S.V r coord.2.2.1 coord.2.2.2.1 *
  S.W r coord.2.2.2.2.1 coord.2.2.2.2.2

def strictlyIrredundantByTriangularPivots {n m p R : Nat} (S : ScaledScheme n m p R) : Prop :=
  ∃ piv : Fin R → (Fin n × Fin m × Fin m × Fin p × Fin p × Fin n),
    (∀ r : Fin R, evalTensorCoord S r (piv r) ≠ 0) ∧
    (∀ r c : Fin R, c.val < r.val → evalTensorCoord S r (piv c) = 0)

theorem irredundant_333_two_vs_three_term_separation :
    ∃ S : ScaledScheme 3 3 3 30,
      S.D = 2 ∧
      brentHolds S ∧
      strictlyIrredundantByTriangularPivots S ∧
      allSingleMSYIntegral S ∧
      allTwoTermIntegral S ∧
      ∃ r0 r1 r2 : Fin 30,
        tr3Scaled S r0 r0 r2 * tr3Scaled S r1 r1 r0 * tr3Scaled S r2 r2 r1 = 64 := by
  sorry

end MSYIntegrality
