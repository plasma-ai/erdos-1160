module

public import Erdos1160.Order1536RankSixMixedAbelianActionRange
import Erdos1160.ElementaryExtensionChartCount
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.Order1536RankSixMixedAbelianActionRange

/-!
# Two active lifts over the mixed abelian kernel

The two binary coordinates used to change each passive lift normalize its
swaps against inversion and the shear independently.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local instance mixedTwoActiveFintype : Fintype MixedAbelianKernelEight := inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance mixedTwoActiveDecidableEq : DecidableEq MixedAbelianKernelEight := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private abbrev MixedKernel := MixedAbelianKernelEight
private abbrev inversion : MulAut MixedKernel := mixedAbelianEightAut 4
private abbrev shear : MulAut MixedKernel := mixedAbelianEightAut 2
private def shortFirst (a : MixedKernel) : Prop := a.toAdd.1.val < 2
private instance (a : MixedKernel) : Decidable (shortFirst a) := inferInstanceAs (Decidable (_ < 2))

private theorem mixedAbelian_simultaneous_swap_normalization :
    ∀ b d : MixedKernel, ∃ c : MixedKernel,
      shortFirst (c * (inversion c)⁻¹ * b) ∧ shortFirst (c * (shear c)⁻¹ * d) := by
  decide +kernel

private theorem exists_mixed_abelian_normalized_passive_lifts {E : Type*} [Group E]
    (S : GroupExtension MixedKernel E RankSixBinaryQuotient) (x : Fin 6 → E)
    (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hα : S.conjAct (x 0) = inversion) (hβ : S.conjAct (x 1) = shear)
    (hrest : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    ∃ y : Fin 6 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      y 0 = x 0 ∧ y 1 = x 1 ∧ (∀ i : Fin 6, i ≠ 0 → i ≠ 1 → S.conjAct (y i) = 1) ∧
      ∀ i : Fin 6, i ≠ 0 → i ≠ 1 →
        (∃ b : {a : MixedKernel // shortFirst a}, y i * y 0 = S.inl b * (y 0 * y i)) ∧
        (∃ d : {a : MixedKernel // shortFirst a}, y i * y 1 = S.inl d * (y 1 * y i)) := by
  classical
  have hsw (i : Fin 6) : ∃ c : MixedKernel,
      (∃ b : {a : MixedKernel // shortFirst a},
        (S.inl c * x i) * x 0 = S.inl b * (x 0 * (S.inl c * x i))) ∧
      (∃ d : {a : MixedKernel // shortFirst a},
        (S.inl c * x i) * x 1 = S.inl d * (x 1 * (S.inl c * x i))) := by
    obtain ⟨b, hb⟩ := mixedAbelianEight_extension_passive_swap S (x 0) (x i)
    obtain ⟨d, hd⟩ := mixedAbelianEight_extension_passive_swap S (x 1) (x i)
    obtain ⟨c, hbc, hdc⟩ := mixedAbelian_simultaneous_swap_normalization b d
    exact ⟨c, ⟨⟨_, hbc⟩, change_activeSwap S _ _ inversion hα b c hb⟩,
      ⟨⟨_, hdc⟩, change_activeSwap S _ _ shear hβ d c hd⟩⟩
  choose c hc using hsw
  let y (i : Fin 6) := if i ≠ 0 ∧ i ≠ 1 then S.inl (c i) * x i else x i
  have h0 : y 0 = x 0 := by simp [y]
  have h1 : y 1 = x 1 := by simp [y]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y ?_ hbij, h0, h1, ?_, ?_⟩
  · intro i
    by_cases hi : i ≠ 0 ∧ i ≠ 1 <;> simp [y, hi, S.rightHom_inl]
  · intro i hi0 hi1
    have htrivial : S.conjAct (S.inl (c i)) = 1 := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
        S.rightHom_inl, map_one]
    simp only [y, ite_eq_left (And.intro hi0 hi1), map_mul, htrivial, hrest i hi0 hi1, one_mul]
  · intro i hi0 hi1
    simpa only [h0, h1, y, ite_eq_left (And.intro hi0 hi1)] using hc i

/-- A fixed inversion and shear marking gives at most thirty-seven bits
of extension data over the mixed abelian kernel. -/
theorem gWith_normalized_mixed_abelian_two_active_six_lifts_le
    (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension MixedAbelianKernelEight E RankSixBinaryQuotient) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = mixedAbelianEightAut 4 ∧ S.conjAct (x 1) = mixedAbelianEightAut 2 ∧
        ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 37 := by
  let FixedA : Set MixedKernel := {z | inversion z = z}
  let FixedB : Set MixedKernel := {z | shear z = z}
  let Common : Set MixedKernel := {z | inversion z = z ∧ shear z = z}
  let Short : Set MixedKernel := {z | shortFirst z}
  let ShortNorm : Set MixedKernel := {z | shortFirst z ∧ z * shear z = 1}
  let A (i : Fin 6) : Set MixedKernel :=
    if i = 0 then FixedA else if i = 1 then FixedB else Set.univ
  let B (p : ElementarySwapPosition (Fin 6)) : Set MixedKernel :=
    if p.val.1 = 0 then if p.val.2 = 1 then Set.univ else Short
    else if p.val.1 = 1 then ShortNorm else Common
  let action (i : Fin 6) : MulAut MixedKernel := if i = 0 then inversion else if i = 1 then shear else 1
  have hchart := gWith_elementary_extension_chart_le P n action A B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hα, hβ, hrest⟩ := hP E hE hPE
    obtain ⟨y, hbij', hy0, hy1, hrest', hsw⟩ :=
      exists_mixed_abelian_normalized_passive_lifts S x hbij hα hβ hrest
    have hα' : S.conjAct (y 0) = inversion := hy0 ▸ hα
    have hβ' : S.conjAct (y 1) = shear := hy1 ▸ hβ
    choose a ha using fun i => mixedAbelianEight_extension_lift_square S (y i)
    refine ⟨S, y, hbij', fun i => ?_, fun i => ?_, fun p => ?_⟩
    · by_cases hi : i = 0
      · subst i; simpa [action] using hα'
      · by_cases hi' : i = 1
        · subst i; simpa [action] using hβ'
        · simpa [action, hi, hi'] using hrest' i hi hi'
    · have hf := fixed_square_of_active_lift S (y i) (a i) (ha i)
      by_cases hi : i = 0
      · subst i
        rw [hα'] at hf
        exact ⟨⟨a 0, by simp [A, FixedA, hf]⟩, ha 0⟩
      · by_cases hi' : i = 1
        · subst i
          rw [hβ'] at hf
          exact ⟨⟨a 1, by simp [A, FixedB, hf]⟩, ha 1⟩
        · exact ⟨⟨a i, by simp [A, hi, hi']⟩, ha i⟩
    · have hj0 : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
      by_cases hi : p.val.1 = 0
      · by_cases hj : p.val.2 = 1
        · obtain ⟨b, hb⟩ := mixedAbelianEight_extension_passive_swap S (y p.val.1) (y p.val.2)
          exact ⟨⟨b, by simp [B, hi, hj]⟩, hb⟩
        · obtain ⟨b, hb⟩ := (hsw p.val.2 hj0 hj).1
          exact ⟨⟨b, by simp [B, hi, hj, Short]⟩, by simpa only [hi] using hb⟩
      · have hj1 : p.val.2 ≠ 1 := by
          intro hj
          have hlt := p.property
          rw [hj] at hlt
          exact hi (by omega)
        by_cases hi' : p.val.1 = 1
        · obtain ⟨b, hb⟩ := (hsw p.val.2 hj0 hj1).2
          have hnorm := activeSwap_mem_norm_ker S (y 1) (y p.val.2) shear hβ'
            (hrest' p.val.2 hj0 hj1) (a 1) b (ha 1) hb
          change b.val * shear b.val = 1 at hnorm
          exact ⟨⟨b, by simp [B, hi', ShortNorm, b.property, hnorm]⟩,
            by simpa only [hi'] using hb⟩
        · obtain ⟨b, hb⟩ := mixedAbelianEight_extension_passive_swap S (y p.val.1) (y p.val.2)
          have hA := fixed_swap_of_passive_lifts S (y 0) (y p.val.1) (y p.val.2)
            (hrest' _ hi hi') (hrest' _ hj0 hj1) b hb
          have hB := fixed_swap_of_passive_lifts S (y 1) (y p.val.1) (y p.val.2)
            (hrest' _ hi hi') (hrest' _ hj0 hj1) b hb
          rw [hα'] at hA
          rw [hβ'] at hB
          exact ⟨⟨b, by simp [B, hi, hi', Common, hA, hB]⟩, hb⟩)
  let aBudget (i : Fin 6) : ℕ := if i = 0 then 4 else if i = 1 then 4 else 8
  let bBudget (p : ElementarySwapPosition (Fin 6)) : ℕ :=
    if p.val.1 = 0 then if p.val.2 = 1 then 8 else 4 else 2
  have hN : Nat.card MixedKernel = 8 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have hFA : Nat.card FixedA = 4 := mixedAbelianEightInvolutionRep_fixed_card 2
  have hFB : Nat.card FixedB = 4 := mixedAbelianEightInvolutionRep_fixed_card 1
  have hC : Nat.card Common = 2 := by
    change Nat.card {z : MixedKernel // inversion z = z ∧ shear z = z} = 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hS : Nat.card Short = 4 := by
    change Nat.card {z : MixedKernel // shortFirst z} = 4
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hSN : Nat.card ShortNorm = 2 := by
    change Nat.card {z : MixedKernel // shortFirst z ∧ z * shear z = 1} = 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hU : Nat.card (Set.univ : Set MixedKernel) = 8 := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ, hN]
  have hA (i : Fin 6) : Nat.card (A i) ≤ aBudget i := by
    by_cases hi : i = 0
    · simpa only [A, aBudget, ite_eq_left hi] using hFA.le
    · by_cases hi' : i = 1
      · simpa only [A, aBudget, ite_eq_right hi, ite_eq_left hi'] using hFB.le
      · simpa only [A, aBudget, ite_eq_right hi, ite_eq_right hi'] using hU.le
  have hB (p : ElementarySwapPosition (Fin 6)) : Nat.card (B p) ≤ bBudget p := by
    by_cases hi : p.val.1 = 0
    · by_cases hj : p.val.2 = 1
      · simpa only [B, bBudget, ite_eq_left hi, ite_eq_left hj] using hU.le
      · simpa only [B, bBudget, ite_eq_left hi, ite_eq_right hj] using hS.le
    · by_cases hi' : p.val.1 = 1
      · simpa only [B, bBudget, ite_eq_right hi, ite_eq_left hi'] using hSN.le
      · simpa only [B, bBudget, ite_eq_right hi, ite_eq_right hi'] using hC.le
  exact hchart.trans ((Nat.mul_le_mul
    (prod_le_prod fun i _ => hA i) (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_normalized_mixed_abelian_two_active_six_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normalized_mixed_abelian_two_active_six_lifts_le
