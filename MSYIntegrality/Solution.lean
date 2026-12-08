/-
  MSYIntegrality/Solution.lean
  Zero-Mathlib constructive kernel proof of
  `MSYIntegrality.irredundant_333_two_vs_three_term_separation`.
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

private def e3 (a b : Nat) (val : Int) : Mat 3 3 :=
  fun i j => if i.val = a ∧ j.val = b then val else 0

private def addM3 (A B : Mat 3 3) : Mat 3 3 :=
  fun i j => A i j + B i j

private def untouched21 : Array (Nat × Nat × Nat) :=
  #[
    (0,0,1), (0,0,2), (0,1,0), (0,1,1), (0,1,2), (0,2,1), (0,2,2),
    (1,0,0), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2),
    (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)
  ]

private def irr333Witness : ScaledScheme 3 3 3 30 where
  D := 2
  U := fun r =>
    if h : r.val < 21 then
      let (i, j, _) := untouched21[r.val]'(by simpa [untouched21] using h)
      e3 i j 2
    else
      let idx := r.val - 21
      let i := idx / 3
      let nxt := (i + 1) % 3
      match idx % 3 with
      | 0 => e3 i i 2
      | 1 => addM3 (e3 i i 2) (e3 nxt i 2)
      | _ => e3 nxt i 2
  V := fun r =>
    if h : r.val < 21 then
      let (_, j, k) := untouched21[r.val]'(by simpa [untouched21] using h)
      e3 j k 2
    else
      let idx := r.val - 21
      let i := idx / 3
      let nxt := (i + 1) % 3
      match idx % 3 with
      | 0 => e3 i i 2
      | 1 => e3 i i 2
      | _ => addM3 (e3 i nxt 2) (e3 i i 1)
  W := fun r =>
    if h : r.val < 21 then
      let (i, _, k) := untouched21[r.val]'(by simpa [untouched21] using h)
      e3 k i 2
    else
      let idx := r.val - 21
      let i := idx / 3
      let nxt := (i + 1) % 3
      match idx % 3 with
      | 0 => addM3 (e3 i i 2) (e3 nxt nxt 1)
      | 1 => e3 nxt nxt (-1)
      | _ => e3 nxt nxt 2

private def mkFin3 (x : Nat) : Fin 3 := ⟨x % 3, Nat.mod_lt x (by decide)⟩

private def irr333Pivots (r : Fin 30) : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  if h : r.val < 21 then
    let (i, j, k) := untouched21[r.val]'(by simpa [untouched21] using h)
    (mkFin3 i, mkFin3 j, mkFin3 j, mkFin3 k, mkFin3 k, mkFin3 i)
  else
    let idx := r.val - 21
    let i := idx / 3
    let nxt := (i + 1) % 3
    match idx % 3 with
    | 0 => (mkFin3 i, mkFin3 i, mkFin3 i, mkFin3 i, mkFin3 i, mkFin3 i)
    | 1 => (mkFin3 i, mkFin3 i, mkFin3 i, mkFin3 i, mkFin3 nxt, mkFin3 nxt)
    | _ => (mkFin3 nxt, mkFin3 i, mkFin3 i, mkFin3 nxt, mkFin3 nxt, mkFin3 nxt)

set_option maxHeartbeats 8000000 in
private theorem irr333_brent : brentHolds irr333Witness := by
  unfold brentHolds
  decide

set_option maxHeartbeats 4000000 in
private theorem irr333_irred : strictlyIrredundantByTriangularPivots irr333Witness := by
  refine ⟨irr333Pivots, ?_, ?_⟩
  · decide
  · decide

set_option maxHeartbeats 4000000 in
private theorem irr333_msy : allSingleMSYIntegral irr333Witness := by
  unfold allSingleMSYIntegral
  dsimp only
  decide

set_option maxHeartbeats 16000000 in
private theorem irr333_two_term : allTwoTermIntegral irr333Witness := by
  unfold allTwoTermIntegral
  dsimp only
  decide

private theorem irr333_three_term :
    tr3Scaled irr333Witness ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨27, by decide⟩ *
    tr3Scaled irr333Witness ⟨24, by decide⟩ ⟨24, by decide⟩ ⟨21, by decide⟩ *
    tr3Scaled irr333Witness ⟨27, by decide⟩ ⟨27, by decide⟩ ⟨24, by decide⟩ = 64 := by
  decide

theorem irredundant_333_two_vs_three_term_separation :
    ∃ S : ScaledScheme 3 3 3 30,
      S.D = 2 ∧
      brentHolds S ∧
      strictlyIrredundantByTriangularPivots S ∧
      allSingleMSYIntegral S ∧
      allTwoTermIntegral S ∧
      ∃ r0 r1 r2 : Fin 30,
        tr3Scaled S r0 r0 r2 * tr3Scaled S r1 r1 r0 * tr3Scaled S r2 r2 r1 = 64 := by
  refine ⟨irr333Witness, rfl, irr333_brent, irr333_irred, irr333_msy, irr333_two_term,
          ⟨21, by decide⟩, ⟨24, by decide⟩, ⟨27, by decide⟩, irr333_three_term⟩

end MSYIntegrality
