module

public import Erdos1160.HigmanSimsVariableWedgeBudget
import all Erdos1160.HigmanSimsLeastCoreCover

/-!
# Independent low-rank scalar outputs from an intrinsic least core
-/

@[expose] public section
set_option autoImplicit false

namespace Erdos1160.Higman
open scoped BigOperators
local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]

def simsWedgeCovectors (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (k : ℕ) : Set (Module.Dual 𝔽₂ W) :=
  {l | l ≠ 0 ∧ IsSimsWedgeSum k (scalarLeadingForm (K := 𝔽₂) β l)}

/-- The good covectors contribute at most 3/4 of all tuples if there are too few.
The chosen wedge count bounds the contribution of all other covectors by 3/16. -/
theorem card_simsWedgeCovectors_gt (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    [Finite V] [Finite W] [Module.Finite 𝔽₂ W] {s t k : ℕ} (halt : ∀ x, β x x = 0)
    (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (hmin : ∀ U : Submodule 𝔽₂ V, Submodule.map₂ β U U = ⊤ → s ≤ Module.finrank 𝔽₂ U)
    (ht : t < s) (ht₂ : 2 ≤ t)
    (hgap : Module.finrank 𝔽₂ W + (k + 2).choose 2 + 4 ≤ (k + 1) * t) :
    2 ^ (t - 2) < Nat.card (simsWedgeCovectors β k) := by
  classical
  let Good := simsWedgeCovectors β k
  let Bad := {l : Module.Dual 𝔽₂ W // l ≠ 0 ∧ ¬ IsSimsWedgeSum k (scalarLeadingForm (K := 𝔽₂) β l)}
  let D (l : Module.Dual 𝔽₂ W) := SimsIsotropicTuple (scalarLeadingForm (K := 𝔽₂) β l) t
  let P := (Nat.card V) ^ t
  let H := 2 ^ t
  let J := 2 ^ (k * t)
  let Y := 2 ^ ((k + 2).choose 2)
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
    by_cases hg : IsSimsWedgeSum k (scalarLeadingForm (K := 𝔽₂) β l)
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
  have hHJ : H * J = (2 ^ (k + 1)) ^ t := by
    change 2 ^ t * 2 ^ (k * t) = (2 ^ (k + 1)) ^ t
    rw [← pow_mul, Nat.add_mul, one_mul, Nat.add_comm (k * t) t, pow_add]
  have hB : Nat.card B * (H * J) ≤ Nat.card Bad * (3 * Y * P) := by
    apply scaled_iso_sum
    intro l
    rw [Nat.mul_comm, hHJ]
    exact (card_simsIsotropicTuple_wedgeSum_le k V _ (hAlt l.val) l.property.2 t).trans
      (Nat.mul_le_mul_right P (simsIsotropicFactor_le_three_mul k))
  have hcard : Nat.card Bad ≤ 2 ^ Module.finrank 𝔽₂ W := by
    apply (Nat.card_le_card_of_injective (fun x : Bad => x.val) Subtype.val_injective).trans_eq
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod, Module.finrank_linearMap_self]
  have hlarge : 2 ^ Module.finrank 𝔽₂ W * Y * 16 ≤ H * J := by
    rw [hHJ, ← pow_mul]
    exact (show 2 ^ Module.finrank 𝔽₂ W * Y * 16 = 2 ^ (Module.finrank 𝔽₂ W + (k + 2).choose 2 + 4)
      from by rw [pow_add, pow_add]; rfl).le.trans (Nat.pow_le_pow_right (by decide) hgap)
  have all : (H * J) * P ≤ (Nat.card Good * (3 * J) + 2 ^ Module.finrank 𝔽₂ W * (3 * Y)) * P := calc
    _ ≤ (Nat.card A + Nat.card B) * (H * J) := (Nat.mul_le_mul_left _ cover).trans_eq (Nat.mul_comm _ _)
    _ = (Nat.card A * H) * J + Nat.card B * (H * J) := by ring
    _ ≤ (Nat.card Good * (3 * P)) * J + (2 ^ Module.finrank 𝔽₂ W) * (3 * Y * P) :=
      Nat.add_le_add (Nat.mul_le_mul_right J hG) (hB.trans (Nat.mul_le_mul_right _ hcard))
    _ = _ := by ring
  have h := Nat.le_of_mul_le_mul_right all (Nat.pow_pos Nat.card_pos)
  by_contra! he
  have hsmall : 4 * Nat.card Good ≤ H := calc
    _ ≤ 4 * 2 ^ (t - 2) := Nat.mul_le_mul_left 4 he
    _ = _ := by rw [show 4 = (2 : ℕ)^2 by decide, ← pow_add, Nat.add_sub_of_le ht₂]
  have hpos : 0 < H * J := Nat.mul_pos (by dsimp [H]; positivity) (by dsimp [J]; positivity)
  nlinarith only [h, hlarge, Nat.mul_le_mul_right J hsmall, hpos]

end Erdos1160.Higman
