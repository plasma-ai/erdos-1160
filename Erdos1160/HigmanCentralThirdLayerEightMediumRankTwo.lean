module

public import Erdos1160.HigmanCentralThirdLayerEightRankTwoChart
public import Erdos1160.HigmanOrderEightRankTwoArithmetic

import Erdos1160.HigmanJacobiRankTwoSupported

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def HasOrderEightRankTwoTailActions {d k : ℕ} (A B : Fin d → Fin k → ZMod 2) : Prop :=
  HasOrderEightSupportedActions (min 6 d) 2 A B ∧
    ((∃ (i : Fin d) (j : Fin k), 2 ≤ i.val ∧ j.val < 2 ∧ A i j ≠ 0) ∨
      (∃ (i : Fin d) (j : Fin k), 2 ≤ i.val ∧ j.val < 2 ∧ B i j ≠ 0))

private theorem orderEightTailOrLeading {d k : ℕ} {A B : Fin d → Fin k → ZMod 2}
    (h : HasOrderEightSupportedActions (min 6 d) 2 A B) :
    HasOrderEightRankTwoTailActions A B ∨ HasOrderEightSupportedActions 2 2 A B := by
  by_cases ht : (∃ (i : Fin d) (j : Fin k), 2 ≤ i.val ∧ j.val < 2 ∧ A i j ≠ 0) ∨
      (∃ (i : Fin d) (j : Fin k), 2 ≤ i.val ∧ j.val < 2 ∧ B i j ≠ 0)
  · exact Or.inl ⟨h, ht⟩
  right
  have hleading (X : Fin d → Fin k → ZMod 2) (hs : HasBinaryArraySupport (min 6 d) 2 X)
      (ht : ¬ ∃ (i : Fin d) (j : Fin k), 2 ≤ i.val ∧ j.val < 2 ∧ X i j ≠ 0) :
      HasBinaryArraySupport 2 2 X := by
    intro i j hij
    by_cases hj : j.val < 2
    · exact Classical.byContradiction fun hx => ht ⟨i, j, hij.resolve_right (Nat.not_le_of_gt hj), hj, hx⟩
    · exact hs i j (Or.inr (Nat.le_of_not_gt hj))
  exact ⟨hleading A h.1 fun ha => ht (Or.inl ha), hleading B h.2 fun hb => ht (Or.inr hb)⟩

private theorem gWith_orderEightRankTwoTailActions_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasJointThreeScalarChart d hk HasOrderEightRankTwoTailActions) (2 ^ ((3 + k) + d)) ≤
      2 ^ orderEightJointChartExponent d k 2 (2 * (d - 3)) (4 * min 6 d) := by
  let X := (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2)
  let F : {p : X // HasOrderEightRankTwoTailActions p.1 p.2} →
      {p : X // HasOrderEightSupportedActions (min 6 d) 2 p.1 p.2} := fun p => ⟨p.val, p.property.1⟩
  have hF : Function.Injective F := fun _ _ he =>
    Subtype.ext (congrArg (fun p : {p : X // HasOrderEightSupportedActions (min 6 d) 2 p.1 p.2} => p.val) he)
  have hcount := (Nat.card_le_card_of_injective F hF).trans
    (card_orderEightSupportedActions_le (min_le_right 6 d) hk)
  rw [show 2 * (min 6 d * 2) = 4 * min 6 d by omega] at hcount
  apply gWith_jointThreeScalarChart_le hd hk _ hcount
  intro A B h
  have hrow (X : Fin d → Fin k → ZMod 2) (i : Fin d) (j : Fin k)
      (hi : 2 ≤ i.val) (hj : j.val < 2) (hij : X i j ≠ 0) :
      2 * (d - 3) ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk X).range := by
    apply two_mul_sub_three_le_finrank_range_restrictedJacobi hk (scalarArrayPairing X) i hi
    simp only [scalarArrayPairing_apply_single]
    by_cases h0 : j.val = 0
    · exact Or.inl (by rwa [← show j = ⟨0, by omega⟩ from Fin.ext h0])
    · have h1 : j.val = 1 := by omega
      exact Or.inr (by rwa [← show j = ⟨1, by omega⟩ from Fin.ext h1])
  rcases h.2 with ⟨i, j, hi, hj, hij⟩ | ⟨i, j, hi, hj, hij⟩
  · exact Or.inl (hrow A i j hi hj hij)
  · exact Or.inr (hrow B i j hi hj hij)

private abbrev OrderEightActionPredicate :=
  (d k : ℕ) → (Fin d → Fin k → ZMod 2) → (Fin d → Fin k → ZMod 2) → Prop

private def HasOrderEightRankTwoProfile (n : ℕ) (P : OrderEightActionPredicate) (G : FiniteGrp.{0}) : Prop :=
  ∃ d k : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ ∃ hk : 2 ≤ k, HasJointThreeScalarChart d hk (P d k) G

private theorem gWith_rankTwoProfile_le_finite (n E : ℕ) (hhi : n ≤ 51) (P : OrderEightActionPredicate)
    (hcount : ∀ d k : ℕ, d + k + 3 = n → 2 ≤ d → ∀ hk : 2 ≤ k,
      gWith (HasJointThreeScalarChart d hk (P d k)) (2 ^ ((3 + k) + d)) ≤ 2 ^ E) :
    gWith (HasOrderEightRankTwoProfile n P) (2 ^ n) ≤ 2 ^ (E + 6) := by
  apply gWith_orderEightChartCover_le_finite n 2 E hhi _
    (fun d k G => ∃ hk : 2 ≤ k, HasJointThreeScalarChart d hk (P d k) G)
  · rintro G _ ⟨d, k, hs, hd, hk, h⟩
    exact ⟨d, k, hs, hd, hk, hk, h⟩
  · intro d k hs hd hk
    apply le_trans ?_ (hcount d k hs hd hk)
    apply gWith_le_of_order_cover
    rintro G _ ⟨_, h⟩
    exact h

private theorem gWith_rankTwoLeading_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 51) :
    gWith (HasOrderEightRankTwoProfile n (fun _ _ => HasOrderEightSupportedActions 2 2)) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 7) + 2 ^ (twoGroupBound n / 4 - 9) := by
  apply le_trans ?_ (sum_orderEightRankTwoLeadingAllowance_le hlo hhi)
  apply gWith_orderEightChartCover_le_weighted n 2 (orderEightRankTwoLeadingAllowance n) _
    (fun d k G => ∃ hk : 2 ≤ k, HasJointThreeScalarChart d hk (HasOrderEightSupportedActions 2 2) G)
  · rintro G _ ⟨d, k, hs, hd, hk, h⟩
    exact ⟨d, k, hs, hd, hk, hk, h⟩
  · intro d k hs hd hk
    have hcount := gWith_orderEightSupportedActions_le hd hk hd hk
    apply (gWith_le_of_order_cover (fun _ _ ⟨_, h⟩ => h)).trans (hcount.trans ?_)
    exact Nat.pow_le_pow_right (by decide) (orderEightRankTwoExponent_le hlo hhi hs hd hk).2.2

private theorem gWith_rankTwo_le_add_of_order_cover (n : ℕ) {P Q R : FiniteGrp.{0} → Prop}
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → Q G ∨ R G) : gWith P n ≤ gWith Q n + gWith R n := by
  have hcover : classesWith P n ⊆ classesWith Q n ∪ classesWith R n := by
    rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
    rcases h G hG hp with hq | hr
    · exact Or.inl ⟨G, ⟨hG, hq⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hr⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite Q n).union
    (classesWith_finite R n))).trans (Set.ncard_union_le _ _)

/-- The exact scalar-rank-two count over exponents 47 through 51 fits
the table budget with a six-bit reserve. -/
theorem gWith_centralThirdLayerEightMediumScalarRankTwo_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 51) :
    gWith (HasCentralThirdLayerEightMediumScalarRank 2) (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 6) := by
  let b := twoGroupBound n / 4
  have hb : 16 ≤ b := by
    have h : ∀ n : Fin 52, 47 ≤ n.val → 16 ≤ twoGroupBound n.val / 4 := by decide +kernel
    exact h ⟨n, by omega⟩ hlo
  let Ext := HasOrderEightRankTwoProfile n (fun _ _ => HasOrderEightExteriorActions 2)
  let Tail := HasOrderEightRankTwoProfile n (fun _ _ => HasOrderEightRankTwoTailActions)
  let Lead := HasOrderEightRankTwoProfile n (fun _ _ => HasOrderEightSupportedActions 2 2)
  have hExt : gWith Ext (2 ^ n) ≤ 2 ^ (b - 10) := by
    rw [show b - 10 = (b - 16) + 6 by omega]
    apply gWith_rankTwoProfile_le_finite n (b - 16) hhi
    intro d k hs hd hk
    have h := (orderEightRankTwoExponent_le hlo hhi hs hd hk).1
    exact (gWith_orderEightExteriorActions_le hd hk).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hTail : gWith Tail (2 ^ n) ≤ 2 ^ (b - 10) := by
    rw [show b - 10 = (b - 16) + 6 by omega]
    apply gWith_rankTwoProfile_le_finite n (b - 16) hhi
    intro d k hs hd hk
    have h := (orderEightRankTwoExponent_le hlo hhi hs hd hk).2.1
    exact (gWith_orderEightRankTwoTailActions_le hd hk).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hLead : gWith Lead (2 ^ n) ≤ 2 ^ (b - 7) + 2 ^ (b - 9) :=
    gWith_rankTwoLeading_le_finite hlo hhi
  have hOr : gWith (fun G => Ext G ∨ Tail G) (2 ^ n) ≤ gWith Ext (2 ^ n) + gWith Tail (2 ^ n) :=
    gWith_rankTwo_le_add_of_order_cover _ fun _ _ h => h
  have hcover : gWith (HasCentralThirdLayerEightMediumScalarRank 2) (2 ^ n) ≤
      gWith (fun G => Ext G ∨ Tail G) (2 ^ n) + gWith Lead (2 ^ n) := by
    apply gWith_rankTwo_le_add_of_order_cover
    intro G hG h
    obtain ⟨d, k, hs, hd, hk, hE | hS⟩ := mediumScalarEightThirdLayer_rankTwo_chart_cover hG h
    · exact Or.inl (Or.inl ⟨d, k, hs, hd, hk, hE⟩)
    · obtain ⟨C, hC, hChart⟩ := hS
      rcases orderEightTailOrLeading hC.2.1 with hT | hL
      · exact Or.inl (Or.inr ⟨d, k, hs, hd, hk, C, ⟨hC.1, hT, hC.2.2⟩, hChart⟩)
      · exact Or.inr ⟨d, k, hs, hd, hk, C, ⟨hC.1, hL, hC.2.2⟩, hChart⟩
  have h₉ : (2 : ℕ) ^ (b - 9) = 2 ^ (b - 10) + 2 ^ (b - 10) := by
    rw [show b - 9 = (b - 10) + 1 by omega, pow_succ, Nat.mul_two]
  have h₆ : (2 : ℕ) ^ (b - 6) = 2 ^ (b - 7) + 2 ^ (b - 7) := by
    rw [show b - 6 = (b - 7) + 1 by omega, pow_succ, Nat.mul_two]
  have h₉₇ : (2 : ℕ) ^ (b - 9) + 2 ^ (b - 9) ≤ 2 ^ (b - 7) := by
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (gWith Ext (2 ^ n) + gWith Tail (2 ^ n)) + gWith Lead (2 ^ n) :=
      hcover.trans (Nat.add_le_add_right hOr _)
    _ ≤ (2 ^ (b - 10) + 2 ^ (b - 10)) + (2 ^ (b - 7) + 2 ^ (b - 9)) :=
      Nat.add_le_add (Nat.add_le_add hExt hTail) hLead
    _ ≤ _ := by
      change _ ≤ 2 ^ (b - 6)
      rw [← h₉, h₆]
      omega

/-- The entire medium scalar family over exponents 47 through 51 fits
the table budget with a five-bit reserve. -/
theorem gWith_centralThirdLayerEightMediumScalar_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 51) :
    gWith HasCentralThirdLayerEightMediumScalar (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 5) := by
  let b := twoGroupBound n / 4
  have hb : 6 ≤ b := by
    have h : ∀ n : Fin 52, 47 ≤ n.val → 6 ≤ twoGroupBound n.val / 4 := by decide +kernel
    exact h ⟨n, by omega⟩ hlo
  calc
    _ ≤ gWith (HasCentralThirdLayerEightMediumScalarRank 2) (2 ^ n) +
      gWith (HasCentralThirdLayerEightMediumScalarRank 3) (2 ^ n) :=
      gWith_rankTwo_le_add_of_order_cover _ fun _ _ h => mediumScalarEightThirdLayer_rank_cover h
    _ ≤ 2 ^ (b - 6) + 2 ^ (b - 6) :=
      Nat.add_le_add (gWith_centralThirdLayerEightMediumScalarRankTwo_le_finite hlo hhi)
        ((gWith_centralThirdLayerEightMediumScalarRankThree_le_finite hlo hhi).trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = _ := by
      change _ = 2 ^ (b - 5)
      rw [show b - 5 = (b - 6) + 1 by omega, pow_succ, Nat.mul_two]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerEightMediumScalar_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerEightMediumScalar_le_finite
