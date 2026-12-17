module

public import Erdos1160.HigmanSimsHomogeneousPropagation

meta import Lean.Elab.Tactic.Omega

/-!
# Recovering the ordinary graded brackets from their core rows
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {L : ℕ → Type*} [∀ i, AddCommGroup (L i)]

/-- The ordinary Jacobi relation on the positive homogeneous layers. -/
def SimsHomogeneousJacobi (B : SimsHomogeneousOperation L 0) : Prop :=
  ∀ (i j k : ℕ), 0 < i → 0 < j → 0 < k → ∀ (x : L i) (y : L j) (z : L k),
    B (i + j) k (B i j x y) z +
      simsHomogeneousCast L (by omega : j + k + i = i + j + k) (B (j + k) i (B j k y z) x) +
      simsHomogeneousCast L (by omega : k + i + j = i + j + k) (B (k + i) j (B k i z x) y) = 0

private theorem simsHomogeneous_eq_swap {B C : SimsHomogeneousOperation L 0}
    (hB : SimsHomogeneousSkew B) (hC : SimsHomogeneousSkew C)
    {i j : ℕ} {x : L i} {y : L j} (h : B i j x y = C i j x y) : B j i y x = C j i y x := by
  rw [hB j i y x, hC j i y x, h]

/-- The difference of two ordinary bracket rows vanishes on the bracket of
two elements on which the full rows agree. -/
theorem simsHomogeneousLeading_rowAnnihilator_bracket {B C : SimsHomogeneousOperation L 0}
    (hB : SimsHomogeneousSkew B) (hC : SimsHomogeneousSkew C)
    (hJB : SimsHomogeneousJacobi B) (hJC : SimsHomogeneousJacobi C)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {x : L i} {y : L j}
    (hx : x ∈ simsHomogeneousRowAnnihilator (fun a b => B a b - C a b) i)
    (hy : y ∈ simsHomogeneousRowAnnihilator (fun a b => B a b - C a b) j) :
    B i j x y ∈ simsHomogeneousRowAnnihilator (fun a b => B a b - C a b) (i + j) := by
  have hx' (k : ℕ) (hk : 0 < k) (z : L k) : B i k x z = C i k x z :=
    sub_eq_zero.mp (hx k hk z)
  have hy' (k : ℕ) (hk : 0 < k) (z : L k) : B j k y z = C j k y z :=
    sub_eq_zero.mp (hy k hk z)
  intro k hk z
  change B (i + j) k (B i j x y) z - C (i + j) k (B i j x y) z = 0
  have hzx := simsHomogeneous_eq_swap hB hC (hx' k hk z)
  have hyzx := simsHomogeneous_eq_swap hB hC (hx' (j + k) (Nat.add_pos_left hj k) (B j k y z))
  have hzxy := simsHomogeneous_eq_swap hB hC (hy' (k + i) (Nat.add_pos_left hk i) (B k i z x))
  have h := hJC i j k hi hj hk x y z
  rw [← hx' j hj y, ← hy' k hk z, ← hzx, ← hyzx, ← hzxy] at h
  exact sub_eq_zero.mpr (add_right_cancel (add_right_cancel ((hJB i j k hi hj hk x y z).trans h.symm)))

/-- Ordinary generation and agreement on the core determine every row
that has an input of weight at least two. -/
theorem simsHomogeneousLeading_eq_of_core {B C : SimsHomogeneousOperation L 0}
    (hB : SimsHomogeneousSkew B) (hC : SimsHomogeneousSkew C)
    (hJB : SimsHomogeneousJacobi B) (hJC : SimsHomogeneousJacobi C)
    (core : Set (L 1)) (hcore : ∀ x ∈ core, ∀ j, 0 < j → ∀ y : L j, B 1 j x y = C 1 j x y)
    (h₂ : AddSubgroup.closure {z : L 2 | ∃ x ∈ core, ∃ y ∈ core, B 1 1 x y = z} = ⊤)
    (hstep : ∀ i, 2 ≤ i →
      AddSubgroup.closure {z : L (i + 1) | ∃ (x : L i), ∃ y ∈ core, B i 1 x y = z} = ⊤) :
    ∀ i j, 0 < i → 0 < j → (2 ≤ i ∨ 2 ≤ j) → ∀ (x : L i) (y : L j), B i j x y = C i j x y := by
  have hc (x : L 1) (hx : x ∈ core) : x ∈ simsHomogeneousRowAnnihilator (fun a b => B a b - C a b) 1 :=
    fun j hj y => sub_eq_zero.mpr (hcore x hx j hj y)
  have hhigh := simsHomogeneousLayerSubgroups_highRows (B := B)
    (simsHomogeneousRowAnnihilator (fun a b => B a b - C a b))
    (fun {i j} hi hj {x y} hx hy => simsHomogeneousLeading_rowAnnihilator_bracket hB hC hJB hJC (i := i) (j := j) hi hj
      (x := x) (y := y) hx hy) core hc h₂ hstep
  intro i j hi hj h x y
  rcases h with h | h
  · exact sub_eq_zero.mp (hhigh i h x j hj y)
  · exact simsHomogeneous_eq_swap hB hC (sub_eq_zero.mp (hhigh j h y i hi x))

end Erdos1160.Higman
