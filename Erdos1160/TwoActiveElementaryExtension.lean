module

public import Erdos1160.CommonFixedFrattiniChart
public import Erdos1160.NormalizedElementaryActiveExtension

import all Erdos1160.CommonFixedFrattiniChart
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import Mathlib.Tactic.Group

/-!
# Two active lifts over an elementary abelian kernel

Normalize the passive swaps against the first active lift. The passive
squares and the swaps between passive lifts belong to the joint fixed
subgroup of the two active actions.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

private theorem exists_normalized_two_active_lifts {N E Q : Type}
    [CommGroup N] [Group E] [CommGroup Q] (S : GroupExtension N E Q)
    (x : Fin 6 → E) (α : MulAut N) (hα2 : α ^ 2 = 1)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hactive : S.conjAct (x 0) = α)
    (hpassive : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    ∃ y : Fin 6 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      y 0 = x 0 ∧ y 1 = x 1 ∧ (∀ i : Fin 6, i ≠ 0 → i ≠ 1 → S.conjAct (y i) = 1) ∧
      ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → ∃ b : activeSwapRepresentatives α hα2,
        y i * y 0 = S.inl b * (y 0 * y i) := by
  classical
  have hk : x 0 ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x 0 ^ 2) = 1
    rw [map_pow, hQ]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  have hsw (i : Fin 6) (hi : i ≠ 0 ∧ i ≠ 1) : ∃ c : N, ∃ b : activeSwapRepresentatives α hα2,
      (S.inl c * x i) * x 0 = S.inl b * (x 0 * (S.inl c * x i)) := by
    obtain ⟨b, hb⟩ := chart_swap S (x 0) (x i)
    have hn := activeSwap_mem_norm_ker S (x 0) (x i) α hactive (hpassive i hi.1 hi.2) a b ha.symm hb
    obtain ⟨c, hc⟩ := exists_activeSwapRepresentative α hα2 ⟨b, hn⟩
    exact ⟨c, ⟨c * (α c)⁻¹ * b, hc⟩, change_activeSwap S _ _ α hactive b c hb⟩
  choose c b hb using hsw
  let y (i : Fin 6) := if hi : i ≠ 0 ∧ i ≠ 1 then S.inl (c i hi) * x i else x i
  have h0 : y 0 = x 0 := by simp [y]
  have h1 : y 1 = x 1 := by simp [y]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y ?_ hbij, h0, h1, ?_, ?_⟩
  · intro i
    by_cases hi : i ≠ 0 ∧ i ≠ 1 <;> simp [y, hi, S.rightHom_inl]
  · intro i hi0 hi1
    have htrivial (c : N) : S.conjAct (S.inl c) = 1 := by
      ext z
      apply S.inl_injective
      rw [S.inl_conjAct_comm, MulAut.one_apply, ← map_mul, ← map_inv, ← map_mul,
        mul_comm c z, mul_inv_cancel_right]
    simp only [y, dite_eq_left (And.intro hi0 hi1), map_mul, htrivial, hpassive i hi0 hi1, one_mul]
  · intro i hi0 hi1
    exact ⟨b i ⟨hi0, hi1⟩, by
      simpa only [h0, y, dite_eq_left (And.intro hi0 hi1)] using hb i ⟨hi0, hi1⟩⟩

/-- With two active actions whose joint fixed subgroup has at most two
elements, the normalized six-generator chart uses at most twenty-nine bits. -/
theorem gWith_normalized_elementary_two_active_six_lifts_le {N Q : Type}
    [CommGroup N] [CommGroup Q] [Finite N] (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hN : Nat.card N = 8) (hN2 : ∀ a : N, a ^ 2 = 1)
    (α β : MulAut N) (hα : α ≠ 1) (hα2 : α ^ 2 = 1) (hβ : β ≠ 1)
    (hcommon : Nat.card {z : N // α z = z ∧ β z = z} ≤ 2) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 6 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ S.conjAct (x 1) = β ∧
        ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 29 := by
  let FixedA : Set N := {z | α z = z}
  let FixedB : Set N := {z | β z = z}
  let Common : Set N := {z | α z = z ∧ β z = z}
  let A (i : Fin 6) : Set N :=
    if i = 0 then FixedA else if i = 1 then FixedB else Common
  let B (p : ElementarySwapPosition (Fin 6)) : Set N :=
    if p.val.1 = 0 then
      if p.val.2 = 1 then Set.univ else activeSwapRepresentatives α hα2
    else if p.val.1 = 1 then FixedB else Common
  let action (i : Fin 6) : MulAut N := if i = 0 then α else if i = 1 then β else 1
  have hchart := gWith_elementary_extension_chart_le P n action A B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hactiveA, hactiveB, hpassive⟩ := hP E hE hPE
    obtain ⟨y, hbij', hy0, hy1, hpassive', hsw⟩ :=
      exists_normalized_two_active_lifts S x α hα2 hQ hbij hactiveA hpassive
    have hα' : S.conjAct (y 0) = α := hy0 ▸ hactiveA
    have hβ' : S.conjAct (y 1) = β := hy1 ▸ hactiveB
    have hsq (i : Fin 6) : ∃ a : N, y i ^ 2 = S.inl a := by
      have hk : y i ^ 2 ∈ S.rightHom.ker := by
        change S.rightHom (y i ^ 2) = 1
        rw [map_pow, hQ]
      obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      exact ⟨a, ha.symm⟩
    choose a ha using hsq
    have hpassiveSq (j i : Fin 6) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
        S.conjAct (y j) (a i) = a i := by
      obtain ⟨b, hb⟩ := chart_swap S (y j) (y i)
      have h := activePairRelation_of_lifts S (y j) (y i) (S.conjAct (y j))
        rfl (hpassive' i hi0 hi1) (a i) b (ha i) hb
      change S.conjAct (y j) (a i) * (a i)⁻¹ * b ^ 2 = 1 at h
      rwa [hN2, mul_one, mul_inv_eq_one] at h
    refine ⟨S, y, hbij', fun i => ?_, fun i => ?_, fun p => ?_⟩
    · by_cases hi : i = 0
      · simpa only [action, hi, ite_eq_left True.intro] using hα'
      · by_cases hi' : i = 1
        · subst i
          simpa [action] using hβ'
        · simpa [action, hi, hi'] using hpassive' i hi hi'
    · by_cases hi : i = 0
      · subst i
        have h := fixed_square_of_active_lift S (y 0) (a 0) (ha 0)
        rw [hα'] at h
        exact ⟨⟨a 0, by simp [A, FixedA, h]⟩, ha 0⟩
      · by_cases hi' : i = 1
        · subst i
          have h := fixed_square_of_active_lift S (y 1) (a 1) (ha 1)
          rw [hβ'] at h
          exact ⟨⟨a 1, by simp [A, FixedB, h]⟩, ha 1⟩
        · have hA := hpassiveSq 0 i hi hi'
          have hB := hpassiveSq 1 i hi hi'
          rw [hα'] at hA
          rw [hβ'] at hB
          exact ⟨⟨a i, by simp [A, Common, hi, hi', hA, hB]⟩, ha i⟩
    · have hj0 : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
      by_cases hi : p.val.1 = 0
      · by_cases hj : p.val.2 = 1
        · obtain ⟨b, hb⟩ := chart_swap S (y p.val.1) (y p.val.2)
          exact ⟨⟨b, by simp [B, hi, hj]⟩, hb⟩
        · obtain ⟨b, hb⟩ := hsw p.val.2 hj0 hj
          exact ⟨⟨b, by simp [B, hi, hj]⟩, by simpa only [hi] using hb⟩
      · have hj1 : p.val.2 ≠ 1 := by
          intro h
          have hlt := p.property
          rw [h] at hlt
          exact hi (by omega)
        obtain ⟨b, hb⟩ := chart_swap S (y p.val.1) (y p.val.2)
        by_cases hi' : p.val.1 = 1
        · have hfa : S.conjAct (y p.val.2) (a p.val.1) = a p.val.1 := by
            rw [hpassive' _ hj0 hj1, MulAut.one_apply]
          have h := activeSwap_fixed_of_fixed_square S _ _ _ _ (ha p.val.1) hfa hb (hN2 b)
          rw [hi', hβ'] at h
          exact ⟨⟨b, by simp [B, hi', FixedB, h]⟩, hb⟩
        · have hA := fixed_swap_of_passive_lifts S (y 0) (y p.val.1) (y p.val.2)
            (hpassive' _ hi hi') (hpassive' _ hj0 hj1) b hb
          have hB := fixed_swap_of_passive_lifts S (y 1) (y p.val.1) (y p.val.2)
            (hpassive' _ hi hi') (hpassive' _ hj0 hj1) b hb
          rw [hα'] at hA
          rw [hβ'] at hB
          exact ⟨⟨b, by simp [B, hi, hi', Common, hA, hB]⟩, hb⟩)
  let aBudget (i : Fin 6) : ℕ := if i = 0 then 4 else if i = 1 then 4 else 2
  let bBudget (p : ElementarySwapPosition (Fin 6)) : ℕ :=
    if p.val.1 = 0 then if p.val.2 = 1 then 8 else 2 else if p.val.1 = 1 then 4 else 2
  have hFA : Nat.card FixedA ≤ 4 := card_fixed_automorphism_order_eight_le hN α hα
  have hFB : Nat.card FixedB ≤ 4 := card_fixed_automorphism_order_eight_le hN β hβ
  have hC : Nat.card Common ≤ 2 := hcommon
  have hR := card_activeSwapRepresentatives_le hN hN2 α hα hα2
  have hA (i : Fin 6) : Nat.card (A i) ≤ aBudget i := by
    by_cases hi : i = 0
    · simpa only [A, aBudget, ite_eq_left hi] using hFA
    · by_cases hi' : i = 1
      · simpa only [A, aBudget, ite_eq_right hi, ite_eq_left hi'] using hFB
      · simpa only [A, aBudget, ite_eq_right hi, ite_eq_right hi'] using hC
  have hB (p : ElementarySwapPosition (Fin 6)) : Nat.card (B p) ≤ bBudget p := by
    by_cases hi : p.val.1 = 0
    · by_cases hj : p.val.2 = 1
      · simp [B, bBudget, hi, hj, hN]
      · simpa only [B, bBudget, ite_eq_left hi, ite_eq_right hj] using hR
    · by_cases hi' : p.val.1 = 1
      · simpa only [B, bBudget, ite_eq_right hi, ite_eq_left hi'] using hFB
      · simpa only [B, bBudget, ite_eq_right hi, ite_eq_right hi'] using hC
  exact hchart.trans ((Nat.mul_le_mul
    (prod_le_prod fun i _ => hA i) (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_normalized_elementary_two_active_six_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normalized_elementary_two_active_six_lifts_le
