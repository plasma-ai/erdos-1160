module

public import Erdos1160.HigmanSimsRankOneMixedSpace
import all Erdos1160.PrimeTriangularPresentation
import Erdos1160.HigmanSimsAllOrdinaryGeneration
import Erdos1160.HigmanSimsDefectExactPivotGeneration

/-!
# Elementary first layers force elementary second layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G]

attribute [local instance] simsReadLayerCommGroup

/-- In a realized chart, brackets of first-layer marks generate the second layer. -/
theorem second_radix_one_of_binaryFirst [Group.IsNilpotent G] (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (j : Fin (P.layout.layerSize 2)) :
    P.radixExponent 2 j = 1 := by
  classical
  obtain ⟨e, _⟩ := W.exists_binaryLayerCoordinates 0 h₁
  have hgen := (W.chart.actual.coreBracket_generates_of_secondMarks P.sites.mark P.sites.weight_mark
    P.sites.a P.sites.b (fun i => W.chart.eq_mark_of_bracket_eq_single
      (P.sites.mark.strictMono (P.sites.lt i)) (W.second i))).1
  have htwo₁ (x : SimsReadAddLayer G 1) : (2 : ℕ) • x = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    ext i
    simp [Pi.smul_apply, nsmul_eq_mul, show (2 : 𝔽₂) = 0 by decide]
  have htwo : (2 : ℕ) • AddMonoidHom.id (SimsReadAddLayer G 2) = 0 := by
    apply AddMonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨x, _, y, _, rfl⟩
    change (2 : ℕ) • simsRightHomogeneousBracket G 1 1 x y = 0
    rw [← map_nsmul, htwo₁, map_zero]
  let X := W.chart.actual
  let x := simsWeightChartProjectedMarks P.layout X.mark X.mark_weight 2
  let S := PrimePresentation.generatorPrefix x j.val
  let T := PrimePresentation.generatorPrefix x (j.val + 1)
  have hpow : x j ^ 2 = 1 := DFunLike.congr_fun htwo (Additive.ofMul (x j))
  have hsmall : Nat.card T ≤ 2 * Nat.card S := by
    dsimp only [T]
    rw [PrimePresentation.generatorPrefix_succ x j]
    exact PrimePresentation.card_closure_insert_pow_le (by decide : 0 < 2) S (x j)
      (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) (hpow ▸ S.one_mem)
  have hrel := X.layer_relIndex 2 (by omega) j
  change S.relIndex T = 2 ^ X.radixExponent 2 j at hrel
  have hcard := S.relIndex_mul_card T
  have hST : S ≤ T := PrimePresentation.generatorPrefix_mono x (Nat.le_succ _)
  rw [inf_eq_left.mpr hST] at hcard
  have hm : 2 ^ P.radixExponent 2 j ≤ 2 := by
    have h := Nat.le_of_mul_le_mul_right (hcard.le.trans hsmall) (show 0 < Nat.card S from Nat.card_pos)
    simpa only [hrel, X, W.radix] using h
  have hpos : 1 ≤ P.radixExponent 2 j := P.1.one_le_blocksFun _
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hm.trans_eq (Nat.pow_one 2).symm)
  omega

/-- Every ordinary layer of a realized binary-first chart has binary radices. -/
theorem radix_one_of_binaryFirst [Group.IsNilpotent G] (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) {i : ℕ} (hi : 1 ≤ i) (j : Fin (P.layout.layerSize i)) :
    P.radixExponent i j = 1 := by
  rcases i with _ | u
  · omega
  rcases u with _ | u
  · exact h₁ j
  rcases u with _ | u
  · exact W.second_radix_one_of_binaryFirst h₁ j
  exact W.higher_radix_one_of_binaryFirst h₁ (by omega) j

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.radix_one_of_binaryFirst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.radix_one_of_binaryFirst
