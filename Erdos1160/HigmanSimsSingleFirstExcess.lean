module

public import Erdos1160.HigmanSimsNonbinaryRemainder
import all Erdos1160.HigmanSimsRankOneFourth
import all Erdos1160.TwoGroupCentralSquaresThirdLayerTwo
import all Erdos1160.PrimeTriangularPresentation

/-!
# One extra bit in the abelianization forces binary commutator layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

open CyclicChartAttachment Subgroup
attribute [local instance] simsReadLayerCommGroup

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G]
  [Group.IsNilpotent G] (W : P.Witness G)

private theorem double_first_eq {A : Type*} [CommGroup A] [Finite A] {d : ℕ}
    (hA : Nat.card A = 2^(d+1)) (hd : Group.rank A = d) (x y : Additive A) :
    (2:ℕ) • x=0 ∨ (2:ℕ) • y=0 ∨ (2:ℕ) • x=(2:ℕ) • y := by
  let R := exponentTwoLayer (⊤ : Subgroup A)
  have hR : Nat.card R=2 := by simpa using card_exponentTwoLayer_top_of_rank_order hA hd
  let sq (x : Additive A) : R := ⟨x.toMul^2,square_mem_exponentTwoLayer (Subgroup.mem_top _)⟩
  obtain ⟨u,_,hu⟩ := (Nat.card_eq_two_iff' (1:R)).mp hR
  by_cases hx : sq x=1
  · exact Or.inl (congrArg (fun v : R => Additive.ofMul v.val) hx)
  by_cases hy : sq y=1
  · exact Or.inr (Or.inl (congrArg (fun v : R => Additive.ofMul v.val) hy))
  have hxy : sq x = sq y := (hu _ hx).trans (hu _ hy).symm
  exact Or.inr (Or.inr (congrArg (fun v : R => Additive.ofMul v.val) hxy))

omit [Group.IsNilpotent G] in
include W in
private theorem radix_one_of_killed_by_two {i : ℕ} (hi : 0 < i)
    (h : ∀ x : SimsReadAddLayer G i, (2:ℕ) • x=0) (j : Fin (P.layout.layerSize i)) :
    P.radixExponent i j=1 := by
  let X := W.chart.actual
  let x := simsWeightChartProjectedMarks P.layout X.mark X.mark_weight i
  let A := PrimePresentation.generatorPrefix x j.val
  let B := PrimePresentation.generatorPrefix x (j.val+1)
  have hpow : x j^2=1 := h (Additive.ofMul (x j))
  have hsmall : Nat.card B ≤ 2*Nat.card A := by
    dsimp only [B]
    rw [PrimePresentation.generatorPrefix_succ x j]
    exact PrimePresentation.card_closure_insert_pow_le (by decide : 0<2) A (x j)
      (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) (hpow ▸ A.one_mem)
  have hrel := X.layer_relIndex i hi j
  change A.relIndex B = 2^X.radixExponent i j at hrel
  have hcard := A.relIndex_mul_card B
  rw [inf_eq_left.mpr (PrimePresentation.generatorPrefix_mono x (Nat.le_succ _))] at hcard
  have hm : 2^P.radixExponent i j ≤ 2 := by
    have he := Nat.le_of_mul_le_mul_right (hcard.le.trans hsmall) (show 0 < Nat.card A from Nat.card_pos)
    simpa only [hrel,X,W.radix] using he
  have hpos : 1 ≤ P.radixExponent i j := P.1.one_le_blocksFun _
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hm.trans_eq (Nat.pow_one 2).symm)
  omega

include W in
/-- If the abelianization has just one extra bit above its generating rank,
every relative index in weights two and above equals two. -/
theorem radix_one_of_single_firstExcess (hG : Nat.card G = 2^m) (hd : Group.rank G = d)
    (hx : P.firstExcess=1) {i : ℕ} (hi : 2 ≤ i) (j : Fin (P.layout.layerSize i)) :
    P.radixExponent i j=1 := by
  let A := SimsReadLayer G 1
  have hcard := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0<1)
  rw [W.radix] at hcard
  change Nat.card A = 2^P.height 1 at hcard
  change P.height 1-d=1 at hx
  have hA : Nat.card A = 2^(d+1) := by rwa [show P.height 1=d+1 by omega] at hcard
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  have hr : Group.rank A=d :=
    ((C.layer_rank 0).trans (Group.rank_congr (simsWeightFactorEquivStrip G 1))).symm.trans
      (C.first_rank.trans hd)
  have hgen := W.chart.actual.coreBracket_generates_of_secondMarks P.sites.mark P.sites.weight_mark
    P.sites.a P.sites.b (fun k => W.chart.eq_mark_of_bracket_eq_single
      (P.sites.mark.strictMono (P.sites.lt k)) (W.second k))
  have htwo : ∀ u, 2 ≤ u → ∀ x : SimsReadAddLayer G u, (2:ℕ) • x=0 := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      have he : (2:ℕ) • AddMonoidHom.id (SimsReadAddLayer G 2) = 0 := by
        apply AddMonoidHom.eq_of_eqOn_dense hgen.1
        rintro _ ⟨x,_,y,_,rfl⟩
        let B := simsRightHomogeneousBracket G 1 1
        change (2:ℕ) • B x y = 0
        rcases double_first_eq hA hr x y with hx | hy | he
        · change ((2:ℕ) • B x) y=0
          rw [← map_nsmul,hx,map_zero,AddMonoidHom.zero_apply]
        · rw [← map_nsmul,hy,map_zero]
        · rw [← map_nsmul,← he,map_nsmul]
          change (2:ℕ) • simsRightHomogeneousBracket G 1 1 x x=0
          rw [simsRightHomogeneousBracket_self (by decide : 0<1),nsmul_zero]
      exact fun x => DFunLike.congr_fun he x
    | succ u hu ih =>
      have he : (2:ℕ) • AddMonoidHom.id (SimsReadAddLayer G (u+1)) = 0 := by
        apply AddMonoidHom.eq_of_eqOn_dense (hgen.2 u hu)
        rintro _ ⟨x,y,_,rfl⟩
        change ((2:ℕ) • simsRightHomogeneousBracket G u 1 x) y = 0
        rw [← map_nsmul,ih,map_zero,AddMonoidHom.zero_apply]
      exact fun x => DFunLike.congr_fun he x
  exact W.radix_one_of_killed_by_two (by omega) (htwo i hi) j

include W in
/-- An abelianization of order twice the minimum allowed by its generating
rank gives binary relative indices in every commutator layer. -/
theorem radix_one_of_card_abelianization_eq_twice_min (hG : Nat.card G = 2^m)
    (hd : Group.rank G = d) (hA : Nat.card (Abelianization G) = 2^(d+1))
    {i : ℕ} (hi : 2 ≤ i) (j : Fin (P.layout.layerSize i)) : P.radixExponent i j=1 := by
  have he := Nat.pow_right_injective (by decide : 1<2) (W.card_abelianization.symm.trans hA)
  apply W.radix_one_of_single_firstExcess hG hd _ hi j
  change P.height 1-d=1
  omega

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.radix_one_of_single_firstExcess' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.radix_one_of_single_firstExcess

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.radix_one_of_card_abelianization_eq_twice_min' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.radix_one_of_card_abelianization_eq_twice_min
