module

public import Erdos1160.HigmanSimsSharpProfileCount
public import Erdos1160.HigmanSimsDepthExponent

import Mathlib.Algebra.BigOperators.Ring.Finset
meta import Lean.Elab.Tactic.Omega

/-!
# The single exponent of the realized fixed-profile Sims bound
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {R : Type} [Group R] [Finite R] [Group.IsNilpotent R]
variable {n s : ℕ} {L : SimsWeightChartLayout n 1}
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart R L (List.finRange n)}

/-- The complete cost fixed by the sites, radices, and breadths, including
the breadth savings on all outside pairs. -/
noncomputable def SimsCurrentSites.sharpRadixExponent (P : SimsCurrentSites L s)
    (e : ∀ u, Fin (L.layerSize u) → ℕ) (b : ℕ → ℕ) (c : ℕ) : ℕ :=
  let h := fun u => ∑ t, e u t
  let Q := (L.layerSize 1 - s).choose 2
  let A := (L.layerSize 1).choose 2 - L.layerSize 2
  let a := fun i => if i = 2 then (simsSelectedThirdPositions P.b).card - L.layerSize 3 else s * L.layerSize i
  let graded := fun i => if i = 2 then a 2 * h 3 else
    min (L.layerSize i * (s * h (i + 1))) (s * (b i * (h i + h (i + 1) - b i + 1)))
  A * h 2 + A * (∑ j ∈ Finset.Icc 3 c, h j) +
    (∑ i ∈ Finset.Ico 2 c, (a i * (∑ j ∈ Finset.Icc (i + 2) c, h j) + graded i)) -
    Q * (∑ i ∈ Finset.Ico 2 c, b i)

/-- Read the fixed-profile cost using an actual chart with these radices. -/
noncomputable def SimsCurrentSites.sharpProfileExponent (P : SimsCurrentSites L s)
    (X : SimsActualWeightChart R L) (b : ℕ → ℕ) (c : ℕ) : ℕ :=
  P.sharpRadixExponent X.radixExponent b c

omit [Finite R] [Group.IsNilpotent R] in
private theorem simsAnchorRadix_eq (W : SimsCurrentWitness P Z 0) :
    W.chart.actual.radixExponent = Z.actual.radixExponent := by
  funext u t
  have hi : 1 ≤ u := by simpa only [L.locate_weight] using L.min_weight (L.locate u t)
  exact congrFun (List.ofFn_injective ((W.prior.allCuts_of_weight_lt SimsCurrentWitness.cap (u + 1)).layer_blocks
    u hi (Nat.lt_succ_self u))) t

/-- Sum the leading and positive-excess costs for groups covered by one realized profile. -/
theorem gWith_le_two_pow_simsSharpProfileExponent_of_cover {m : ℕ} (b : ℕ → ℕ)
    (anchor : SimsCurrentWitness P Z 0) (ha : ∀ u, 0 < u → P.breadth anchor.chart.actual u = b u)
    (family : FiniteGrp.{0} → Prop) (c : ℕ) (hc : 2 ≤ c) (hweight : ∀ t, L.weight t ≤ c)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G →
      ∃ X : SimsStoredWeightChart G L (List.finRange n),
        SimsStoredChartPrefix X Z (Finset.univ.sup L.weight + 1) 0 ∧
        (∀ p t, X.power p t < X.actual.rawRadix t) ∧
        (∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t) ∧
        (∀ j, X.bracket (P.mark (P.a j)) (P.mark (P.b j)) = fun t => if t = L.locate 2 j then 1 else 0) ∧
        (∀ z, X.bracket (L.locate 2 (P.thirdSite z).1) (P.mark (P.thirdSite z).2) =
          fun t => if t = L.locate 3 z then 1 else 0) ∧
        ∀ u, 0 < u → P.breadth X.actual u = b u) :
    gWith family (2 ^ m) ≤ 2 ^ P.sharpProfileExponent Z.actual b c := by
  classical
  let h := fun u => ∑ t, Z.actual.radixExponent u t
  let D := (L.layerSize 1).choose 2
  let Q := (L.layerSize 1 - s).choose 2
  let A := D - L.layerSize 2
  let F := (simsSelectedThirdPositions P.b).card - L.layerSize 3
  let a := fun i => if i = 2 then F else s * L.layerSize i
  let higher := fun i => min (L.layerSize i * (s * h (i + 1))) (s * (b i * (h i + h (i + 1) - b i + 1)))
  let graded := fun i => if i = 2 then a 2 * h 3 else higher i
  let first := h 2 * (D - Q - L.layerSize 2) + (h 2 - b 2) * Q
  let cost := P.positiveExcessCost anchor.chart.actual
  have hrad := simsAnchorRadix_eq anchor
  have hz (u : ℕ) (hu : c < u) : h u = 0 := by
    let : IsEmpty (Fin (L.layerSize u)) := ⟨fun p => by
      have hloc := hweight (L.locate u p)
      rw [L.locate_weight] at hloc
      omega⟩
    simp [h]
  have hbtop : b c = 0 := by
    rw [← ha c (by omega)]
    apply P.breadth_eq_zero_of_successor anchor.chart.actual (by omega)
    rw [hrad]
    exact hz (c + 1) (by omega)
  have hb : b 2 ≤ h 2 := by
    have bound := (P.breadth_spec anchor.chart.actual (by decide : 0 < 2)).1
    rw [ha 2 (by decide), hrad] at bound
    exact bound
  have hr : L.layerSize 2 ≤ D - Q := by
    have hsites := Nat.card_le_card_of_injective P.secondSite P.secondSite.injective
    simpa only [Nat.card_fin, card_simsFirstPairWithCoreEndpoint] using hsites
  have hQ : Q ≤ D := Nat.choose_le_choose 2 (Nat.sub_le _ _)
  have hfirst : first + Q * b 2 = A * h 2 := calc
    _ = h 2 * (D - Q - L.layerSize 2) + ((h 2 - b 2) + b 2) * Q := by dsimp [first]; rw [Nat.add_mul]; ac_rfl
    _ = h 2 * ((D - Q - L.layerSize 2) + Q) := by rw [Nat.sub_add_cancel hb, Nat.mul_add]
    _ = _ := by rw [show D - Q - L.layerSize 2 + Q = A by dsimp [A]; omega, Nat.mul_comm]
  have hcond : first + (if 2 < c then Q * b 2 else 0) = A * h 2 := by
    by_cases hlt : 2 < c
    · simpa only [ite_eq_left hlt] using hfirst
    · have he : c = 2 := by omega
      have hb₂ : b 2 = 0 := he ▸ hbtop
      simpa only [ite_eq_right hlt, hb₂, Nat.mul_zero] using hfirst
  have hcost (ξ : ℕ) (_ : ξ ∈ Finset.Ico 1 (c - 1)) :
      cost ξ + Q * b (ξ + 2) = A * h (ξ + 2) + ∑ i ∈ Finset.Ico 2 (c - ξ), a i * h (i + 1 + ξ) := by
    have eq := P.positiveExcessCost_add_credit_of_lastWeight anchor.chart.actual c hweight ξ
    dsimp only at eq
    rw [hrad, ha _ (by omega), Nat.add_comm 2 ξ] at eq
    exact eq
  have he := simsDepthTransitionProductExponent c A Q first (A * h 2) h b a graded cost hbtop hcond hcost
  have hterminal : higher c = 0 := by simp [higher, hz (c + 1) (by omega)]
  have hgraded : (∑ i ∈ Finset.Ico 2 c, graded i) = F * h 3 + ∑ i ∈ Finset.Icc 3 c, higher i := by
    by_cases hlt : 2 < c
    · have hgt : 3 ≤ c := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_succ_top hgt, hterminal, Nat.add_zero]
      have hg : graded 2 = F * h 3 := by simp [graded, a]
      rw [hg]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_Ico.mp hi).1
      simp [graded, show i ≠ 2 by omega]
    · have heq : c = 2 := by omega
      rw [heq, Finset.Ico_self, Finset.Icc_eq_empty_of_lt (by decide : 2 < 3), Finset.sum_empty, Finset.sum_empty,
        hz 3 (by omega), Nat.mul_zero, Nat.zero_add]
  have hfirstCount : Nat.card (SimsRealizedLeadingRows P Z (b 2)) ≤ 2 ^ (first + F * h 3) := by
    refine (card_simsRealizedLeadingRows P Z (b 2)).trans_eq ?_
    dsimp only
    simp only [← pow_mul, ← pow_add]
    congr 1
    dsimp [first, D, Q, F, h]
    ac_rfl
  have hbound := gWith_le_simsLeadingProfile_of_cover b anchor ha family c hweight hcover
  have htotal : gWith family (2 ^ m) ≤
      2 ^ (first + (∑ t ∈ Finset.range (c - 2), cost (1 + t)) + ∑ i ∈ Finset.Ico 2 c, graded i) := by
    refine hbound.trans ((Nat.mul_le_mul_right _ hfirstCount).trans_eq ?_)
    rw [← pow_add, hgraded]
    congr 1
    change (first + F * h 3) + ((∑ u ∈ Finset.Icc 3 c, higher u) +
      ∑ j ∈ Finset.range (c - 2), cost (j + 1)) = _
    simp only [Nat.add_comm 1]
    ac_rfl
  apply htotal.trans_eq
  congr 1
  exact Nat.eq_sub_of_add_eq he

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_le_two_pow_simsSharpProfileExponent_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_le_two_pow_simsSharpProfileExponent_of_cover
