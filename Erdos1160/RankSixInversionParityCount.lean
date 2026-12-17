module

public import Erdos1160.RankSixElementaryCyclicAction

import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.SingleActiveExtension

/-!
# Rank-six charts with one inversion and prescribed passive square parities

When the passive square parities are prescribed, the matching active swap
parities reduce the marked inversion chart to thirty-seven bits.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension Finset

/-- The mixed abelian kernel on which the marked active lift acts by inversion. -/
abbrev InversionMixedKernelEight := Multiplicative (ZMod 4 × ZMod 2)

local instance : Fintype InversionMixedKernelEight := inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance : DecidableEq InversionMixedKernelEight := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

/-- Parity in the cyclic coordinate of order four. -/
def inversionMixedParity (z : InversionMixedKernelEight) : ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z.toAdd.1

private def smallInversionSwap (z : InversionMixedKernelEight) : Prop := z.toAdd.1.val < 2

private instance (z : InversionMixedKernelEight) : Decidable (smallInversionSwap z) :=
  inferInstanceAs (Decidable (z.toAdd.1.val < 2))

private theorem square_translate_has_small_inversion_swap :
    ∀ b : InversionMixedKernelEight, ∃ c : InversionMixedKernelEight,
      smallInversionSwap (c ^ 2 * b) := by
  decide +kernel

private theorem square_translate_inversion_parity :
    ∀ c b : InversionMixedKernelEight, inversionMixedParity (c ^ 2 * b) = inversionMixedParity b := by
  decide +kernel

private theorem inversion_pair_has_equal_parity :
    ∀ a b : InversionMixedKernelEight, a⁻¹ * a⁻¹ * b ^ 2 = 1 →
      inversionMixedParity a = inversionMixedParity b := by
  decide +kernel

private theorem card_parity_fibre (ε : ZMod 2) :
    Nat.card {a : InversionMixedKernelEight // inversionMixedParity a = ε} = 4 := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ e : ZMod 2,
    Fintype.card {a : InversionMixedKernelEight // inversionMixedParity a = e} = 4) ε

private theorem card_inversion_fixed :
    Nat.card {a : InversionMixedKernelEight // a⁻¹ = a} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem card_small_inversion_swap_fibre (ε : ZMod 2) :
    Nat.card {a : InversionMixedKernelEight // inversionMixedParity a = ε ∧ smallInversionSwap a} = 2 := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ e : ZMod 2,
    Fintype.card {a : InversionMixedKernelEight // inversionMixedParity a = e ∧ smallInversionSwap a} = 2) ε

private theorem passive_square_after_translate {E : Type*} [Group E]
    (S : GroupExtension InversionMixedKernelEight E RankSixBinaryQuotient)
    (y : E) (hy : S.conjAct y = 1) (c a : InversionMixedKernelEight) (ha : y ^ 2 = S.inl a) :
    (S.inl c * y) ^ 2 = S.inl (c ^ 2 * a) := by
  rw [(commute_inl_of_trivial_lift S y hy c).symm.mul_pow, ha, map_mul, map_pow]

/-- For a fixed pattern of passive square parities, inversion charts over
the mixed order-eight kernel contribute at most `2 ^ 37` classes. -/
theorem gWith_single_inversion_six_lifts_of_passive_parities_le
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (parity : Fin 6 → ZMod 2)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension InversionMixedKernelEight E RankSixBinaryQuotient) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = MulEquiv.inv InversionMixedKernelEight ∧
        (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
        ∀ i ≠ 0, ∃ a : InversionMixedKernelEight, x i ^ 2 = S.inl a ∧ inversionMixedParity a = parity i) :
    gWith P n ≤ 2 ^ 37 := by
  classical
  let N := InversionMixedKernelEight
  let α : MulAut N := MulEquiv.inv N
  let Fixed : Set N := {b | b⁻¹ = b}
  let A (i : Fin 6) : Set N := if i = 0 then Fixed else {a | inversionMixedParity a = parity i}
  let B (p : ElementarySwapPosition (Fin 6)) : Set N :=
    if p.val.1 = 0 then {b | inversionMixedParity b = parity p.val.2 ∧ smallInversionSwap b} else Fixed
  let action (i : Fin 6) : MulAut N := if i = 0 then α else 1
  have hchart := gWith_elementary_extension_chart_le P n action A B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hactive, hpassive, hsq⟩ := hP E hE hPE
    have swaps (v w : E) : ∃ b : N, w * v = S.inl b * (v * w) := by
      have hk : w * v * (v * w)⁻¹ ∈ S.rightHom.ker := by
        change S.rightHom (w * v * (v * w)⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [mul_comm (S.rightHom w) (S.rightHom v), mul_inv_cancel]
      obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩
    have hnormalize (i : Fin 6) (hi : i ≠ 0) : ∃ c b : N,
        (S.inl c * x i) * x 0 = S.inl b * (x 0 * (S.inl c * x i)) ∧
        smallInversionSwap b := by
      obtain ⟨b, hb⟩ := swaps (x 0) (x i)
      obtain ⟨c, hc⟩ := square_translate_has_small_inversion_swap b
      refine ⟨c, c ^ 2 * b, ?_, hc⟩
      have hc' := change_activeSwap S (x 0) (x i) α hactive b c hb
      change S.inl c * x i * x 0 =
        S.inl (c * (c⁻¹)⁻¹ * b) * (x 0 * (S.inl c * x i)) at hc'
      simpa only [inv_inv, pow_two] using hc'
    choose c b hb using hnormalize
    let y (i : Fin 6) := if hi : i = 0 then x 0 else S.inl (c i hi) * x i
    have hy0 : y 0 = x 0 := by simp [y]
    have hyactive : S.conjAct (y 0) = α := by rw [hy0]; exact hactive
    have hypassive (i : Fin 6) (hi : i ≠ 0) : S.conjAct (y i) = 1 := by
      have hc : S.conjAct (S.inl (c i hi)) = 1 :=
        MonoidHom.mem_ker.mp (S.ker_rightHom_le_ker_conjAct
          (MonoidHom.mem_ker.mpr (S.rightHom_inl (c i hi))))
      simp only [y, dite_eq_right hi, map_mul, hc, hpassive i hi, one_mul]
    have hysq (i : Fin 6) (hi : i ≠ 0) : ∃ a : N, y i ^ 2 = S.inl a ∧ inversionMixedParity a = parity i := by
      obtain ⟨a, hia, hpa⟩ := hsq i hi
      refine ⟨c i hi ^ 2 * a, ?_, (square_translate_inversion_parity _ _).trans hpa⟩
      simpa only [y, dite_eq_right hi] using
        passive_square_after_translate S (x i) (hpassive i hi) (c i hi) a hia
    refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y ?_ hbij, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · subst i; rw [hy0]
      · simp [y, hi, S.rightHom_inl]
    · intro i
      by_cases hi : i = 0
      · subst i
        simpa only [action, ite_eq_left rfl] using hyactive
      · simpa only [action, ite_eq_right hi] using hypassive i hi
    · intro i
      by_cases hi : i = 0
      · subst i
        have hk : y 0 ^ 2 ∈ S.rightHom.ker := by
          change S.rightHom (y 0 ^ 2) = 1
          rw [map_pow, rankSixBinaryQuotient_square]
        obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
        have ha' := fixed_square_of_active_lift S (y 0) a ha.symm
        rw [hyactive] at ha'
        change a⁻¹ = a at ha'
        exact ⟨⟨a, by simpa [A, Fixed] using ha'⟩, ha.symm⟩
      · obtain ⟨a, ha, hp⟩ := hysq i hi
        exact ⟨⟨a, by simpa [A, hi] using hp⟩, ha⟩
    · intro p
      have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
      by_cases hi : p.val.1 = 0
      · have hBswap : y p.val.2 * y 0 = S.inl (b p.val.2 hj) * (y 0 * y p.val.2) := by
          simpa only [y, dite_eq_right hj, hy0] using (hb p.val.2 hj).1
        obtain ⟨a, ha, hpa⟩ := hysq p.val.2 hj
        have hpair := activePairRelation_of_lifts S (y 0) (y p.val.2) α hyactive
          (hypassive p.val.2 hj) a (b p.val.2 hj) ha hBswap
        have hrel : a⁻¹ * a⁻¹ * (b p.val.2 hj) ^ 2 = 1 := hpair
        have hp := (inversion_pair_has_equal_parity _ _ hrel).symm.trans hpa
        exact ⟨⟨b p.val.2 hj, by simp [B, hi, hp, (hb p.val.2 hj).2]⟩, by simpa only [hi] using hBswap⟩
      · obtain ⟨b', hb'⟩ := swaps (y p.val.1) (y p.val.2)
        have hfix := fixed_swap_of_passive_lifts S (y 0) (y p.val.1) (y p.val.2)
          (hypassive p.val.1 hi) (hypassive p.val.2 hj) b' hb'
        rw [hyactive] at hfix
        change b'⁻¹ = b' at hfix
        exact ⟨⟨b', by simpa [B, hi, Fixed] using hfix⟩, hb'⟩)
  have hA (i : Fin 6) : Nat.card (A i) ≤ 4 := by
    by_cases hi : i = 0
    · simp only [A, ite_eq_left hi]
      change Nat.card {a : InversionMixedKernelEight // a⁻¹ = a} ≤ 4
      rw [card_inversion_fixed]
    · simp only [A, ite_eq_right hi]
      change Nat.card {a : InversionMixedKernelEight // inversionMixedParity a = parity i} ≤ 4
      rw [card_parity_fibre]
  have hB (p : ElementarySwapPosition (Fin 6)) :
      Nat.card (B p) ≤ if p.val.1 = 0 then 2 else 4 := by
    by_cases hp : p.val.1 = 0
    · simp only [B, ite_eq_left hp]
      change Nat.card {a : InversionMixedKernelEight //
        inversionMixedParity a = parity p.val.2 ∧ smallInversionSwap a} ≤ 2
      rw [card_small_inversion_swap_fibre]
    · simp only [B, ite_eq_right hp]
      change Nat.card {a : InversionMixedKernelEight // a⁻¹ = a} ≤ 4
      rw [card_inversion_fixed]
  exact hchart.trans ((Nat.mul_le_mul (prod_le_prod fun i _ => hA i)
    (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_single_inversion_six_lifts_of_passive_parities_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_single_inversion_six_lifts_of_passive_parities_le
