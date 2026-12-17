module

public import Erdos1160.HigmanCentralThirdLayerEightJointChart
public import Erdos1160.HigmanOrderEightFiniteArithmetic
public import Erdos1160.HigmanOrderEightMediumActions

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

/-- The first scalar projection has exact rank `r`, and all scalar
projections have rank at most three. -/
def HasCentralThirdLayerEightMediumScalarRank (r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : EightCentralCoordinates G) (c : EightLayerPairing G),
      RepresentsEightLayerPairing e c ∧
        Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range = r ∧
        ∀ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 3

/-- The medium scalar family is covered by the exact ranks two and three. -/
theorem mediumScalarEightThirdLayer_rank_cover {G : FiniteGrp.{0}}
    (h : HasCentralThirdLayerEightMediumScalar G) :
    HasCentralThirdLayerEightMediumScalarRank 2 G ∨ HasCentralThirdLayerEightMediumScalarRank 3 G := by
  obtain ⟨hcent, e, c, hc, hr₂, hcap⟩ := h
  have hr₃ := hcap (LinearMap.proj 0)
  obtain h | h : Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range = 2 ∨
      Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range = 3 := by omega
  · exact Or.inl ⟨hcent, e, c, hc, h, hcap⟩
  · exact Or.inr ⟨hcent, e, c, hc, h, hcap⟩

/-- Normalizing the first scalar leaves both additional action arrays of
rank at most three. -/
theorem mediumScalarEightThirdLayer_exactRank_chart_cover {G : FiniteGrp.{0}} {n r : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerEightMediumScalarRank r G) :
    ∃ (d k : ℕ), d + k + 3 = n ∧ r ≤ d ∧
      ∃ hk : r ≤ k, HasJointThreeScalarChart d hk
        (fun A B => HasBinaryArrayRankAtMost 3 A ∧ HasBinaryArrayRankAtMost 3 B) G := by
  obtain ⟨hcent, e, c, hc, hr, hcap⟩ := h
  obtain ⟨d, k, hdk, _, hd, hk⟩ := exists_eightLayer_dimensions_of_order hG (thirdLayer_card_of_three_coordinates e)
  obtain ⟨s, hsd, hsk, hs, C, hC, hLow, hChart⟩ := exists_diagonalJointEightChart hd hk hcent e c hc
  have hsr := hs.trans hr
  clear hs
  subst s
  exact ⟨d, k, hdk, hsd, hsk, C,
    ⟨hC.1, ⟨hLow 1 3 (hcap (LinearMap.proj 1)), hLow 2 3 (hcap (LinearMap.proj 2))⟩, hC.2.2⟩, hChart⟩

private theorem gWith_orderEight_le_add_of_cover (n : ℕ) {P Q R : FiniteGrp.{0} → Prop}
    (h : ∀ G, P G → Q G ∨ R G) : gWith P n ≤ gWith Q n + gWith R n := by
  have hcover : classesWith P n ⊆ classesWith Q n ∪ classesWith R n := by
    rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
    rcases h G hp with hq | hr
    · exact Or.inl ⟨G, ⟨hG, hq⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hr⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite Q n).union
    (classesWith_finite R n))).trans (Set.ncard_union_le _ _)

/-- A chart with an exterior action has an additional independent Jacobi
constraint for each pair avoiding one fixed generator. -/
theorem gWith_orderEightExteriorActions_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasJointThreeScalarChart d hk (HasOrderEightExteriorActions r)) (2 ^ ((3 + k) + d)) ≤
      2 ^ orderEightJointChartExponent d k r ((d - 1).choose 2) (6 * (d + k)) := by
  exact gWith_jointThreeScalarChart_le hd hk _ (card_orderEightExteriorActions_le d k r)
    (fun _ _ h => orderEightExteriorActions_jacobiRank hk h)

/-- A chart with both additional actions supported in a leading rectangle
uses two bits per entry for those actions. -/
theorem gWith_orderEightSupportedActions_le {d k r a b : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (ha : a ≤ d) (hb : b ≤ k) :
    gWith (HasJointThreeScalarChart d hk (HasOrderEightSupportedActions a b)) (2 ^ ((3 + k) + d)) ≤
      2 ^ orderEightJointChartExponent d k r 0 (2 * (a * b)) := by
  exact gWith_jointThreeScalarChart_le hd hk _ (card_orderEightSupportedActions_le ha hb)
    (fun _ _ _ => Or.inl (Nat.zero_le _))

private theorem gWith_mediumRankThreeChart_le {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 51)
    (hsum : d + k + 3 = n) (hd : 3 ≤ d) (hk : 3 ≤ k) :
    gWith (HasJointThreeScalarChart d hk
      (fun A B => HasBinaryArrayRankAtMost 3 A ∧ HasBinaryArrayRankAtMost 3 B)) (2 ^ ((3 + k) + d)) ≤
      2 ^ (twoGroupBound n / 4 - 198) := by
  obtain ⟨hExt, hSup⟩ := orderEightRankThreeExponent_le hlo hhi hsum hd hk
  have hE := gWith_orderEightExteriorActions_le hd hk
  have hS := gWith_orderEightSupportedActions_le hd hk (Nat.le_refl d) hk
  rw [show 2 * (d * 3) = 6 * d by omega] at hS
  let Q := HasJointThreeScalarChart d hk (HasOrderEightExteriorActions 3)
  let R := HasJointThreeScalarChart d hk (HasOrderEightSupportedActions d 3)
  have hcover := gWith_orderEight_le_add_of_cover (2 ^ ((3 + k) + d)) (Q := Q) (R := R)
    (P := HasJointThreeScalarChart d hk
      (fun A B => HasBinaryArrayRankAtMost 3 A ∧ HasBinaryArrayRankAtMost 3 B)) (fun _ h => by
    obtain ⟨C, hC, hChart⟩ := h
    rcases orderEightExteriorOrSupported (r := 3) hC.2.1.1 hC.2.1.2 with hE | hS
    · exact Or.inl ⟨C, ⟨hC.1, hE, hC.2.2⟩, hChart⟩
    · exact Or.inr ⟨C, ⟨hC.1, hS, hC.2.2⟩, hChart⟩)
  have hE' : gWith Q (2 ^ ((3 + k) + d)) ≤ 2 ^ (twoGroupBound n / 4 - 199) :=
    hE.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hS' : gWith R (2 ^ ((3 + k) + d)) ≤ 2 ^ (twoGroupBound n / 4 - 199) :=
    hS.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ gWith Q (2 ^ ((3 + k) + d)) + gWith R (2 ^ ((3 + k) + d)) := hcover
    _ ≤ 2 ^ (twoGroupBound n / 4 - 199) + 2 ^ (twoGroupBound n / 4 - 199) := Nat.add_le_add hE' hS'
    _ = _ := by rw [show twoGroupBound n / 4 - 198 = (twoGroupBound n / 4 - 199) + 1 by omega, pow_succ, Nat.mul_two]

/-- The exact scalar-rank-three count over exponents 47 through 51
fits the table budget with a 192-bit reserve. -/
theorem gWith_centralThirdLayerEightMediumScalarRankThree_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 51) :
    gWith (HasCentralThirdLayerEightMediumScalarRank 3) (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 192) := by
  have h := gWith_orderEightChartCover_le_finite n 3 (twoGroupBound n / 4 - 198) hhi
    (HasCentralThirdLayerEightMediumScalarRank 3)
    (fun d k G => ∃ hk : 3 ≤ k, HasJointThreeScalarChart d hk
      (fun A B => HasBinaryArrayRankAtMost 3 A ∧ HasBinaryArrayRankAtMost 3 B) G)
    (fun _ hG hG' => by
      obtain ⟨d, k, hdk, hd, hk, hC⟩ := mediumScalarEightThirdLayer_exactRank_chart_cover hG hG'
      exact ⟨d, k, hdk, hd, hk, hk, hC⟩)
    (fun d k hsum hd hk => by
      apply le_trans ?_ (gWith_mediumRankThreeChart_le hlo hhi hsum hd hk)
      apply gWith_le_of_order_cover
      rintro G _ ⟨hk', hG⟩
      exact hG)
  have hbudget : 198 ≤ twoGroupBound n / 4 := by
    have h0 : ∀ n : Fin 52, 47 ≤ n.val → 198 ≤ twoGroupBound n.val / 4 := by decide +kernel
    exact h0 ⟨n, by omega⟩ hlo
  exact h.trans_eq (congrArg (2 ^ ·) (by omega))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerEightMediumScalarRankThree_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerEightMediumScalarRankThree_le_finite
