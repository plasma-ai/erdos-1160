module

public import Erdos1160.KleinFixed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A character of degree three on the involution section

Its fixed space under the Sylow subgroup is zero. For F the odd part
of the Sylow centralizer, the fixed rank is a multiple of three. A
nonzero coefficient on the section makes that rank positive, so F acts
trivially and hence has order one.
-/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows Erdos1160.PairedPrime

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G] {P : Sylow 2 G} {t : G}
variable {K : Subgroup G} {h : ℕ}

local instance kleinThreePrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem binary_multiplicities (χ : Irr G) (ht : orderOf t = 2)
    (F : Subgroup G) [Fintype F] (hc : ∀ z : F, Commute t z.val) :
    ∃ a b : ℕ, fixedRank χ F.subtype = a + b ∧
      (Nat.card F : ℂ)⁻¹ * ∑ z : F, χ (t * z.val) = (a : ℂ) - b := by
  classical
  obtain ⟨m, hm⟩ := exists_average_expansion F t ht hc χ
  have hu : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have he := sum_phase (1 : ZMod 2)
  rw [hu, sum_pair zero_ne_one, phase_zero_right, ite_eq_right one_ne_zero] at he
  have hneg : phase (1 : ZMod 2) 1 = -1 := by linear_combination he
  refine ⟨m 0, m 1, ?_, ?_⟩
  · have he := fixedRank_sum χ F.subtype
    have h0 := hm 0
    simp only [averageColumn, ZMod.val_zero, pow_zero, one_mul, hu, sum_pair zero_ne_one,
      phase_zero_right, mul_one] at h0
    exact_mod_cast he.symm.trans h0
  · simpa only [averageColumn, ZMod.val_one, pow_one, hu, sum_pair zero_ne_one, phase_zero_left,
      hneg, mul_one, mul_neg_one, sub_eq_add_neg] using hm 1

private theorem four_sum {A : Type} [One A] [Fintype A] (hP : Nat.card A = 4) (f : A → ℂ)
    (z : ℂ) (hf : ∀ x, x ≠ 1 → f x = z) :
    ∑ x, f x = f 1 + 3 * z := by
  classical
  rw [← add_sum_erase _ _ (mem_univ 1),
    sum_congr (s₁ := univ.erase 1) rfl (fun x hx => hf x (mem_erase.mp hx).1),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
    hP, nsmul_eq_mul]
  norm_num

theorem Section.positive_rank [Fintype K] (S : Section P t K h) (χ : Irr G)
    (hb : (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (t * k.val) ≠ 0) : 0 < fixedRank χ K.subtype := by
  obtain ⟨a, b, hr, hs⟩ := binary_multiplicities χ S.order K S.comm
  by_contra! h
  rw [show a = 0 by omega, show b = 0 by omega, Nat.cast_zero, sub_self] at hs
  exact hb hs

theorem Section.three [IsSimpleGroup G] [Fintype K] (S : Section P t K h)
    (hns : ¬ Group.IsSolvable G) (χ : Irr G) (hne : χ ≠ Irr.one)
    (hd : χ.degreeNat = 3) (ht : χ t = -1)
    (hb : (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (t * k.val) ≠ 0) : h = Nat.card K := by
  classical
  let : Fintype P.toSubgroup := Fintype.ofFinite _
  let F := K ⊓ centralizer (P : Set G)
  let : Fintype F := Fintype.ofFinite _
  have hK := S.positive_rank χ hb
  have hF : 0 < fixedRank χ F.subtype :=
    hK.trans_le (fixedRank_mono χ _ _ fun z => ⟨⟨z.val, z.property.1⟩, rfl⟩)
  have hP : fixedRank χ P.toSubgroup.subtype = 0 := by
    have hsum := four_sum S.card (fun a : P.toSubgroup => χ a.val) (-1) (fun a ha =>
      (χ.toClassFunction.apply_eq_of_isConj (S.fusion a.val t
        ((Subgroup.orderOf_coe a).trans (S.involutions a ha)) S.order)).trans ht)
    have he := (fixedRank_sum χ P.toSubgroup.subtype).symm
    simp only [Subgroup.coe_subtype, hsum, Subgroup.coe_one, Irr.degreeNat_spec, hd] at he
    norm_num at he
    exact he
  let φ : P.toSubgroup × F →* G := {
    toFun := fun z => z.1.val * z.2.val
    map_one' := by simp
    map_mul' := by
      rintro ⟨a, x⟩ ⟨b, y⟩
      change a.val * b.val * (x.val * y.val) = a.val * x.val * (b.val * y.val)
      have he := mem_centralizer_iff.mp x.property.2 b.val b.property
      rw [mul_assoc, ← mul_assoc b.val, he, mul_assoc x.val, mul_assoc] }
  have hφ : fixedRank χ φ = 0 := Nat.eq_zero_of_le_zero
    ((fixedRank_mono χ φ P.toSubgroup.subtype (fun a => ⟨(a, 1), mul_one _⟩)).trans_eq hP)
  have he := fixedRank_sum χ φ
  rw [hφ, Nat.cast_zero, mul_eq_zero] at he
  have he' := he.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  have hsum := four_sum S.card (fun a : P.toSubgroup => ∑ z : F, χ (a.val * z.val))
    (∑ z : F, χ (t * z.val)) (S.fixed_sum F rfl χ)
  rw [Fintype.sum_prod_type] at he'
  change ∑ a : P.toSubgroup, ∑ z : F, χ (a.val * z.val) = 0 at he'
  rw [hsum] at he'
  simp only [Subgroup.coe_one, one_mul] at he'
  obtain ⟨a, b, hr, hs⟩ := binary_multiplicities χ S.order F
    (fun z => S.comm ⟨z.val, z.property.1⟩)
  have hzero : ((fixedRank χ F.subtype : ℕ) : ℂ) + 3 * ((a : ℂ) - b) = 0 := by
    rw [← hs, ← fixedRank_sum]
    simp only [Subgroup.coe_subtype]
    linear_combination (Nat.card F : ℂ)⁻¹ * he'
  have hnat : fixedRank χ F.subtype + 3 * a = 3 * b := by
    have he : (fixedRank χ F.subtype : ℂ) + 3 * a = 3 * b := by linear_combination hzero
    exact_mod_cast he
  apply S.trivial
  apply fixedRank_eq χ hns hne F
  have := fixedRank_le χ F.subtype
  omega

end Erdos1160.Klein
