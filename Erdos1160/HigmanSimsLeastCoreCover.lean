module

public import Erdos1160.HigmanSimsIsotropicTupleCount
public import Erdos1160.HigmanSimsLeadingWedgeRows

public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.BigOperators.Ring.Finset
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

/-!
# Decomposable output covectors forced by a least Sims core
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
open LinearMap (BilinForm)
local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]
variable (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)

/-- The nonzero output functionals whose scalar bracket is a wedge. -/
def simsDecomposableCovectors : Set (Module.Dual 𝔽₂ W) :=
  {l | l ≠ 0 ∧ IsSimsDecomposableForm (scalarLeadingForm (K := 𝔽₂) β l)}

/-- The span of a short tuple cannot generate the full bracket image. A nonzero
functional on its image quotient kills every bracket of the tuple. -/
theorem exists_simsIsotropicCovector_of_short_tuple {s t : ℕ}
    (hmin : ∀ U : Submodule 𝔽₂ V, Submodule.map₂ β U U = ⊤ → s ≤ Module.finrank 𝔽₂ U)
    (ht : t < s) (v : Fin t → V) :
    ∃ l : Module.Dual 𝔽₂ W, l ≠ 0 ∧ ∀ i j, scalarLeadingForm (K := 𝔽₂) β l (v i) (v j) = 0 := by
  let U := Submodule.span 𝔽₂ (Set.range v)
  let K := Submodule.map₂ β U U
  have hd : Module.finrank 𝔽₂ U ≤ t := by
    simpa only [U, Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := 𝔽₂) v
  have hk : K ≠ ⊤ := fun he => ht.not_ge ((hmin U he).trans hd)
  obtain ⟨l, hl, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => hk (Submodule.dualAnnihilator_eq_bot_iff.mp h) : K.dualAnnihilator ≠ ⊥)
  have hv (i : Fin t) : v i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  exact ⟨l, hn, fun i j => (Submodule.mem_dualAnnihilator l).mp hl _ (Submodule.apply_mem_map₂ β (hv i) (hv j))⟩

private theorem scaled_iso_sum {I : Type*} [Finite I] {D : I → Type*} [∀ i, Finite (D i)] {q bound : ℕ}
    (h : ∀ i, Nat.card (D i) * q ≤ bound) : Nat.card ((i : I) × D i) * q ≤ Nat.card I * bound := by
  classical
  let _ := Fintype.ofFinite I
  rw [Nat.card_sigma, Finset.sum_mul]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [Nat.card_eq_fintype_card])

private theorem covector_count_arithmetic {κ r t : ℕ} (hgap : r + 6 ≤ 2 * t)
    (hcover : 2 ^ t * 2 ^ t ≤ κ * (3 * 2 ^ t) + 15 * 2 ^ r) : 2 ^ (t - 2) < κ := by
  by_contra! he
  have ht : 2 ≤ t := by omega
  have hsmall : 4 * κ ≤ 2 ^ t := calc
    _ ≤ 4 * 2 ^ (t - 2) := Nat.mul_le_mul_left _ he
    _ = _ := by rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_add, Nat.add_sub_of_le ht]
  have hlarge : 64 * 2 ^ r ≤ 2 ^ t * 2 ^ t := calc
    _ = 2 ^ (r + 6) := by rw [pow_add, Nat.mul_comm]; rfl
    _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) hgap
    _ = _ := by rw [two_mul, pow_add]
  have hp : 0 < 2 ^ t * 2 ^ t := by positivity
  nlinarith only [hcover, hlarge, Nat.mul_le_mul_right (2 ^ t) hsmall, hp]

/-- The incidence cover by short isotropic tuples forces more than 2^(t-2)
nonzero decomposable output covectors. The two scalar bounds count tuples in the same ambient space. -/
theorem card_simsDecomposableCovectors_gt [Finite V] [Finite W]
    [Module.Finite 𝔽₂ W] {s t : ℕ} (halt : ∀ x, β x x = 0)
    (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (hmin : ∀ U : Submodule 𝔽₂ V, Submodule.map₂ β U U = ⊤ → s ≤ Module.finrank 𝔽₂ U)
    (ht : t < s) (hgap : Module.finrank 𝔽₂ W + 6 ≤ 2 * t) :
    2 ^ (t - 2) < Nat.card (simsDecomposableCovectors β) := by
  classical
  let Good := simsDecomposableCovectors β
  let Bad := {l : Module.Dual 𝔽₂ W // l ≠ 0 ∧ ¬IsSimsDecomposableForm (scalarLeadingForm (K := 𝔽₂) β l)}
  let D (l : Module.Dual 𝔽₂ W) := SimsIsotropicTuple (scalarLeadingForm (K := 𝔽₂) β l) t
  let P := (Nat.card V) ^ t
  let H := 2 ^ t
  let : Finite (Module.Dual 𝔽₂ W) := Finite.of_injective (fun l : Module.Dual 𝔽₂ W => (l : W → 𝔽₂)) DFunLike.coe_injective
  have hAlt (l : Module.Dual 𝔽₂ W) : (scalarLeadingForm (K := 𝔽₂) β l).IsAlt := by
    intro x
    change l (β x x) = 0
    rw [halt, map_zero]
  let A := (l : Good) × D l.val
  let B := (l : Bad) × D l.val
  let read : A ⊕ B → Fin t → V := Sum.elim (fun x => x.2.val) (fun x => x.2.val)
  have hsurj : Function.Surjective read := by
    intro v
    obtain ⟨l, hl, he⟩ := exists_simsIsotropicCovector_of_short_tuple β hmin ht v
    by_cases hg : IsSimsDecomposableForm (scalarLeadingForm (K := 𝔽₂) β l)
    · exact ⟨.inl ⟨⟨l, hl, hg⟩, v, he⟩, rfl⟩
    · exact ⟨.inr ⟨⟨l, hl, hg⟩, v, he⟩, rfl⟩
  have cover : P ≤ Nat.card A + Nat.card B := by
    simpa only [Nat.card_fun, Nat.card_fin, Nat.card_sum] using Nat.card_le_card_of_surjective read hsurj
  have hG : Nat.card A * H ≤ Nat.card Good * (3 * P) := by
    apply scaled_iso_sum
    intro l
    have hn : scalarLeadingForm (K := 𝔽₂) β l.val ≠ 0 := by
      rw [← map_zero (scalarLeadingForm (K := 𝔽₂) β)]
      exact fun hn => l.property.1 (scalarLeadingForm_injective β hspan hn)
    exact (Nat.mul_comm _ _).le.trans (card_simsIsotropicTuple_mul_two_pow_le _ (hAlt _) hn t)
  have hB : Nat.card B * (H * H) ≤ Nat.card Bad * (15 * P) := by
    apply scaled_iso_sum
    intro l
    have h := card_simsIsotropicTuple_mul_four_pow_le _ (hAlt l.val) l.property.2 t
    rw [Nat.mul_comm (4 ^ t)] at h
    simpa only [show (4 : ℕ) = 2 * 2 by decide, mul_pow] using h
  have hcard : Nat.card Bad ≤ 2 ^ Module.finrank 𝔽₂ W := by
    apply (Nat.card_le_card_of_injective (fun x : Bad => x.val) Subtype.val_injective).trans_eq
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod, Module.finrank_linearMap_self]
  apply covector_count_arithmetic hgap
  have all : (H * H) * P ≤ (Nat.card Good * (3 * H) + 15 * 2 ^ Module.finrank 𝔽₂ W) * P := calc
    _ ≤ (Nat.card A + Nat.card B) * (H * H) := (Nat.mul_le_mul_left (H * H) cover).trans_eq (Nat.mul_comm _ _)
    _ = (Nat.card A * H) * H + Nat.card B * (H * H) := by rw [Nat.add_mul, Nat.mul_assoc]
    _ ≤ (Nat.card Good * (3 * P)) * H + (2 ^ Module.finrank 𝔽₂ W) * (15 * P) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hG) (hB.trans (Nat.mul_le_mul_right _ hcard))
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right all (Nat.pow_pos Nat.card_pos)

/-- A basis selected inside the decomposable covectors supplies at least s-2
independent wedges for the original full leading table. -/
theorem hasSimsDecomposableLeadingSpan_of_covector_count {s d r : ℕ} [Module.Finite 𝔽₂ W]
    (bV : Module.Basis (Fin d) 𝔽₂ V) (bW : Module.Basis (Fin r) 𝔽₂ W)
    (halt : ∀ x, β x x = 0) (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (hcount : 2 ^ (s - 1 - 2) < Nat.card (simsDecomposableCovectors β)) :
    HasSimsDecomposableLeadingSpan (simsLeadingTable β bV bW) (s - 2) := by
  classical
  let : Finite W := Finite.of_injective bW.equivFun bW.equivFun.injective
  let : Finite (Module.Dual 𝔽₂ W) := Finite.of_injective (fun l : Module.Dual 𝔽₂ W => (l : W → 𝔽₂)) DFunLike.coe_injective
  let X := simsDecomposableCovectors β
  let U := Submodule.span 𝔽₂ X
  let inc (l : X) : U := ⟨l.val, Submodule.subset_span l.property⟩
  have hcard := Nat.card_le_card_of_injective inc (fun a b he => Subtype.ext (congrArg (fun u : U => u.val) he))
  rw [Module.natCard_eq_pow_finrank (K := 𝔽₂) (V := U), Nat.card_zmod] at hcard
  have hdim : s - 1 - 2 < Module.finrank 𝔽₂ U := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hcount.trans_le hcard)
  obtain ⟨f, hf, _, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq 𝔽₂ X
  let j := Fin.castLEEmb (show s - 2 ≤ Module.finrank 𝔽₂ U by omega)
  choose u v h using fun i : Fin (s - 2) => (hf (j i)).2
  exact hasSimsDecomposableLeadingSpan_of_factor β bV bW halt hspan (fun i => f (j i)) (hfi.comp j j.injective)
    u v h

/-- A least core of size s forces s-2 independent decomposable forms once twice
the short tuple length reaches the output dimension plus six. -/
theorem hasSimsDecomposableLeadingSpan_of_leastCore {s d r : ℕ}
    (bV : Module.Basis (Fin d) 𝔽₂ V) (bW : Module.Basis (Fin r) 𝔽₂ W)
    (halt : ∀ x, β x x = 0) (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (hmin : ∀ U : Submodule 𝔽₂ V, Submodule.map₂ β U U = ⊤ → s ≤ Module.finrank 𝔽₂ U)
    (hgap : r + 6 ≤ 2 * (s - 1)) :
    HasSimsDecomposableLeadingSpan (simsLeadingTable β bV bW) (s - 2) := by
  let : Finite V := Finite.of_injective bV.equivFun bV.equivFun.injective
  let : Finite W := Finite.of_injective bW.equivFun bW.equivFun.injective
  let : Module.Finite 𝔽₂ W := Module.Finite.of_basis bW
  have hr : Module.finrank 𝔽₂ W = r := by simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis bW
  exact hasSimsDecomposableLeadingSpan_of_covector_count β bV bW halt hspan
    (card_simsDecomposableCovectors_gt β halt hspan hmin (by omega : s - 1 < s) (hr.symm ▸ hgap))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsDecomposableCovectors_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsDecomposableCovectors_gt

/--
info: 'Erdos1160.Higman.hasSimsDecomposableLeadingSpan_of_leastCore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.hasSimsDecomposableLeadingSpan_of_leastCore
