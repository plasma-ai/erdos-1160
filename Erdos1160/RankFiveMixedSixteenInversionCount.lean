module

public import Erdos1160.RankSixElementaryCyclicAction

import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.SingleActiveExtension
import Mathlib.Data.Fin.VecNotation

/-!
# Rank-five charts with one inversion and a marked odd square

When the passive square parities are prescribed, the matching active swap
parities reduce the marked inversion chart to thirty-eight bits.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension Finset

/-- The mixed abelian kernel on which the marked active lift acts by inversion. -/
abbrev InversionMixedKernelSixteen := Multiplicative (ZMod 4 × (Fin 2 → ZMod 2))

local instance inversionSixteenFintype : Fintype InversionMixedKernelSixteen := inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance inversionSixteenDecidableEq : DecidableEq InversionMixedKernelSixteen := inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

/-- The elementary abelian quotient for the rank-five charts. -/
abbrev RankFiveInversionBinaryQuotient := Multiplicative (Fin 5 → ZMod 2)

theorem rankFiveInversionBinaryQuotient_square (q : RankFiveInversionBinaryQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- Parity in the cyclic coordinate of order four. -/
def inversionSixteenParity (z : InversionMixedKernelSixteen) : ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z.toAdd.1

private def smallInversionSwap (z : InversionMixedKernelSixteen) : Prop := z.toAdd.1.val < 2

private instance (z : InversionMixedKernelSixteen) : Decidable (smallInversionSwap z) :=
  inferInstanceAs (Decidable (z.toAdd.1.val < 2))

private theorem square_translate_has_small_inversion_swap :
    ∀ b : InversionMixedKernelSixteen, ∃ c : InversionMixedKernelSixteen,
      smallInversionSwap (c ^ 2 * b) := by
  decide +kernel

private theorem square_translate_inversion_parity :
    ∀ c b : InversionMixedKernelSixteen, inversionSixteenParity (c ^ 2 * b) = inversionSixteenParity b := by
  decide +kernel

private theorem inversion_pair_has_equal_parity :
    ∀ a b : InversionMixedKernelSixteen, a⁻¹ * a⁻¹ * b ^ 2 = 1 →
      inversionSixteenParity a = inversionSixteenParity b := by
  decide +kernel

private theorem card_parity_fibre (ε : ZMod 2) :
    Nat.card {a : InversionMixedKernelSixteen // inversionSixteenParity a = ε} = 8 := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ e : ZMod 2,
    Fintype.card {a : InversionMixedKernelSixteen // inversionSixteenParity a = e} = 8) ε

private theorem card_inversion_fixed :
    Nat.card {a : InversionMixedKernelSixteen // a⁻¹ = a} = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem card_small_inversion_swap_fibre (ε : ZMod 2) :
    Nat.card {a : InversionMixedKernelSixteen // inversionSixteenParity a = ε ∧ smallInversionSwap a} = 4 := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ e : ZMod 2,
    Fintype.card {a : InversionMixedKernelSixteen // inversionSixteenParity a = e ∧ smallInversionSwap a} = 4) ε

private def specialActive (a : InversionMixedKernelSixteen) : Prop :=
  a⁻¹ = a ∧ (a.toAdd.2 = 0 ∨ a.toAdd.2 = Pi.single 0 1)

private def specialOdd (a : InversionMixedKernelSixteen) : Prop :=
  inversionSixteenParity a = 1 ∧ a.toAdd.2 = 0

private theorem card_special_active :
    Nat.card {a : InversionMixedKernelSixteen // specialActive a} = 4 := by
  change Nat.card {a : InversionMixedKernelSixteen //
    a⁻¹ = a ∧ (a.toAdd.2 = 0 ∨ a.toAdd.2 = Pi.single 0 1)} = 4
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem card_special_odd :
    Nat.card {a : InversionMixedKernelSixteen // specialOdd a} = 2 := by
  change Nat.card {a : InversionMixedKernelSixteen //
    inversionSixteenParity a = 1 ∧ a.toAdd.2 = 0} = 2
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem special_odd_square_translate :
    ∀ c a : InversionMixedKernelSixteen, specialOdd a → specialOdd (c ^ 2 * a) := by
  unfold specialOdd
  decide +kernel

private theorem passive_square_after_translate {E : Type*} [Group E]
    (S : GroupExtension InversionMixedKernelSixteen E RankFiveInversionBinaryQuotient)
    (y : E) (hy : S.conjAct y = 1) (c a : InversionMixedKernelSixteen) (ha : y ^ 2 = S.inl a) :
    (S.inl c * y) ^ 2 = S.inl (c ^ 2 * a) := by
  rw [(commute_inl_of_trivial_lift S y hy c).symm.mul_pow, ha, map_mul, map_pow]

/-- For a fixed pattern of passive square parities, inversion charts over
the mixed order-sixteen kernel contribute at most `2 ^ 38` classes. -/
theorem gWith_single_inversion_five_lifts_with_marked_odd_square_le
    (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension InversionMixedKernelSixteen E RankFiveInversionBinaryQuotient) (x : Fin 5 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = MulEquiv.inv InversionMixedKernelSixteen ∧
        (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
        (∃ a : InversionMixedKernelSixteen, x 0 ^ 2 = S.inl a ∧
          (a.toAdd.2 = 0 ∨ a.toAdd.2 = Pi.single 0 1)) ∧
        (∃ a : InversionMixedKernelSixteen, x 1 ^ 2 = S.inl a ∧
          inversionSixteenParity a = 1 ∧ a.toAdd.2 = 0) ∧
        ∀ i ≠ 0, ∃ a : InversionMixedKernelSixteen, x i ^ 2 = S.inl a ∧
          inversionSixteenParity a = (Pi.single 1 (1 : ZMod 2) : Fin 5 → ZMod 2) i) :
    gWith P n ≤ 2 ^ 38 := by
  classical
  let N := InversionMixedKernelSixteen
  let α : MulAut N := MulEquiv.inv N
  let Fixed : Set N := {b | b⁻¹ = b}
  let parity := (Pi.single 1 (1 : ZMod 2) : Fin 5 → ZMod 2)
  let A (i : Fin 5) : Set N :=
    if i = 0 then {a | specialActive a} else if i = 1 then {a | specialOdd a}
    else {a | inversionSixteenParity a = parity i}
  let B (p : ElementarySwapPosition (Fin 5)) : Set N :=
    if p.val.1 = 0 then {b | inversionSixteenParity b = parity p.val.2 ∧ smallInversionSwap b} else Fixed
  let action (i : Fin 5) : MulAut N := if i = 0 then α else 1
  have hchart := gWith_elementary_extension_chart_le P n action A B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hactive, hpassive, ⟨a₀, ha₀, hwa₀⟩, ⟨a₁, ha₁, hpa₁, hwa₁⟩, hsq⟩ := hP E hE hPE
    have swaps (v w : E) : ∃ b : N, w * v = S.inl b * (v * w) := by
      have hk : w * v * (v * w)⁻¹ ∈ S.rightHom.ker := by
        change S.rightHom (w * v * (v * w)⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [mul_comm (S.rightHom w) (S.rightHom v), mul_inv_cancel]
      obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩
    have hnormalize (i : Fin 5) (hi : i ≠ 0) : ∃ c b : N,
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
    let y (i : Fin 5) := if hi : i = 0 then x 0 else S.inl (c i hi) * x i
    have hy0 : y 0 = x 0 := by simp [y]
    have hyactive : S.conjAct (y 0) = α := by rw [hy0]; exact hactive
    have hypassive (i : Fin 5) (hi : i ≠ 0) : S.conjAct (y i) = 1 := by
      have hc : S.conjAct (S.inl (c i hi)) = 1 :=
        MonoidHom.mem_ker.mp (S.ker_rightHom_le_ker_conjAct
          (MonoidHom.mem_ker.mpr (S.rightHom_inl (c i hi))))
      simp only [y, dite_eq_right hi, map_mul, hc, hpassive i hi, one_mul]
    have hysq (i : Fin 5) (hi : i ≠ 0) : ∃ a : N, y i ^ 2 = S.inl a ∧ inversionSixteenParity a = parity i := by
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
        have ha' := fixed_square_of_active_lift S (x 0) a₀ ha₀
        rw [hactive] at ha'
        change a₀⁻¹ = a₀ at ha'
        refine ⟨⟨a₀, ?_⟩, by simpa only [hy0] using ha₀⟩
        simp only [A, ite_eq_left rfl]
        change specialActive a₀
        exact ⟨ha', hwa₀⟩
      · by_cases hi' : i = 1
        · subst i
          have hao : specialOdd (c 1 hi ^ 2 * a₁) :=
            special_odd_square_translate (c 1 hi) a₁ ⟨hpa₁, hwa₁⟩
          refine ⟨⟨c 1 hi ^ 2 * a₁, ?_⟩, ?_⟩
          · simp only [A, ite_eq_right hi, ite_true]
            change specialOdd (c 1 hi ^ 2 * a₁)
            exact hao
          · simpa only [y, dite_eq_right hi] using
              passive_square_after_translate S (x 1) (hpassive 1 hi) (c 1 hi) a₁ ha₁
        · obtain ⟨a, ha, hp⟩ := hysq i hi
          refine ⟨⟨a, ?_⟩, ha⟩
          simp only [A, ite_eq_right hi, ite_eq_right hi']
          exact hp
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
  let aBudget (i : Fin 5) : ℕ := if i = 0 then 4 else if i = 1 then 2 else 8
  have hA (i : Fin 5) : Nat.card (A i) ≤ aBudget i := by
    by_cases hi : i = 0
    · simp only [A, aBudget, ite_eq_left hi]
      change Nat.card {a : N // specialActive a} ≤ 4
      exact card_special_active.le
    · by_cases hi' : i = 1
      · simp only [A, aBudget, ite_eq_right hi, ite_eq_left hi']
        change Nat.card {a : N // specialOdd a} ≤ 2
        exact card_special_odd.le
      · simp only [A, aBudget, ite_eq_right hi, ite_eq_right hi']
        change Nat.card {a : N // inversionSixteenParity a = parity i} ≤ 8
        exact (card_parity_fibre (parity i)).le
  have hB (p : ElementarySwapPosition (Fin 5)) :
      Nat.card (B p) ≤ if p.val.1 = 0 then 4 else 8 := by
    by_cases hp : p.val.1 = 0
    · simp only [B, ite_eq_left hp]
      change Nat.card {a : N // inversionSixteenParity a = parity p.val.2 ∧ smallInversionSwap a} ≤ 4
      exact (card_small_inversion_swap_fibre (parity p.val.2)).le
    · simp only [B, ite_eq_right hp]
      change Nat.card {a : N // a⁻¹ = a} ≤ 8
      exact card_inversion_fixed.le
  exact hchart.trans ((Nat.mul_le_mul (prod_le_prod fun i _ => hA i)
    (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_single_inversion_five_lifts_with_marked_odd_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_single_inversion_five_lifts_with_marked_odd_square_le
