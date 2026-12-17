module

public import Erdos1160.FrattiniQuotientStructure
public import Erdos1160.HigmanClassTwoEffectiveContribution
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.OrderSixtyFourFrattiniQuotient
public import Erdos1160.ThirdLayerCommutatorPairing
public import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo

/-!
# Rank-five groups of order 128

The Frattini subgroup has order four. A central subgroup of order two in
it bounds the next layer, and quotienting by that subgroup keeps rank five.
The central elementary case is a single fixed-dimension Burnside average.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private theorem order128_rankFive_layer_card {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 128) (hr : Group.rank G = 5) :
    Nat.card (exponentTwoLayer (⊤ : Subgroup G)) = 4 := by
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 7) hG
  have h := (exponentTwoLayer (⊤ : Subgroup G)).card_mul_index
  rw [index_exponentTwoLayer_top_of_isPGroup hp, hr, hG] at h
  omega

/-- A rank-five group of order 128 has a central subgroup of order two
in its Frattini subgroup, with rank-five quotient of order 64. -/
theorem order128_rankFive_central_frattini_quotient {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 128) (hr : Group.rank G = 5) :
    ∃ Z : Subgroup G, ∃ hcenter : Z ≤ center G,
      letI := normal_of_le_center hcenter
      Nat.card Z = 2 ∧ Z ≤ frattini G ∧
        Nat.card (G ⧸ Z) = 64 ∧ Group.rank (G ⧸ Z) = 5 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 7) hG
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have hR : Nat.card R = 4 := order128_rankFive_layer_card hG hr
  obtain ⟨Z, hZ, hcenter, hZR⟩ := exists_central_prime_le_normal hp R (by rw [hR]; decide)
  let : Z.Normal := normal_of_le_center hcenter
  have hZF : Z ≤ frattini G := hZR.trans (exponentTwoLayer_top_eq_frattini hp).le
  refine ⟨Z, hcenter, hZ, hZF, ?_, (rank_eq_rank_quotient_of_le_frattini Z hZF).symm.trans hr⟩
  have h := Z.card_mul_index
  rw [Z.index_eq_card, hZ, hG] at h
  omega

private theorem exponentTwoLayer_top_eq_square_closure {G : Type*} [Group G]
    (h : Higman.HasCentralElementarySquares G) :
    exponentTwoLayer (⊤ : Subgroup G) = closure (Set.range fun g : G => g ^ 2) := by
  let S := closure (Set.range fun g : G => g ^ 2)
  let : S.Normal := normal_of_le_center h.1
  let q := QuotientGroup.mk' S
  have hsq (x : G ⧸ S) : x ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective S x
    exact (map_pow q a 2).symm.trans ((QuotientGroup.eq_one_iff _).mpr
      (subset_closure ⟨a, rfl⟩))
  have hcomm (x y : G ⧸ S) : Commute x y := by
    have hinv (a : G ⧸ S) : a⁻¹ = a :=
      inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsq a)
    show x * y = y * x
    rw [← hinv (x * y), mul_inv_rev, hinv x, hinv y]
  have hle : exponentTwoLayer (⊤ : Subgroup G) ≤ (QuotientGroup.mk' S).ker :=
    exponentTwoLayer_top_le_ker q (fun x y => hcomm (q x) (q y)) (fun x => hsq (q x))
  rw [QuotientGroup.ker_mk'] at hle
  exact le_antisymm hle ((closure_le _).mpr (by
    rintro _ ⟨g, rfl⟩
    exact square_mem_exponentTwoLayer (mem_top g)))

private theorem order128_rankFive_higman {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 128) (hr : Group.rank G = 5) (h : Higman.HasCentralElementarySquares G) :
    ∃ b : Higman.Idx 5 → Fin 2 → ZMod 2, Higman.Spans b ∧ Nonempty (Higman.HG b ≃* G) := by
  obtain ⟨d, k, b, hb, ⟨e⟩⟩ := Higman.exists_spanning_higman_of_central_squares h.1 h.2
  let S := closure (Set.range fun g : Higman.HG b => g ^ 2)
  have he := Nat.card_congr (S.equivMapOfInjective e.toMonoidHom e.injective).toEquiv
  have hcard : 2 ^ k = 4 := calc
    _ = Nat.card S := (Higman.card_square_closure_HG hb).symm
    _ = Nat.card (S.map e.toMonoidHom) := he
    _ = Nat.card (exponentTwoLayer (⊤ : Subgroup G)) := by
      change Nat.card ((closure (Set.range fun g : Higman.HG b => g ^ 2)).map e.toMonoidHom) = _
      rw [Higman.map_square_closure_eq e, exponentTwoLayer_top_eq_square_closure h]
    _ = _ := order128_rankFive_layer_card hG hr
  have hk := Nat.pow_right_injective Nat.prime_two.one_lt (show 2 ^ k = 2 ^ 2 from hcard)
  have hdcard := (Higman.card_HG b).symm.trans ((Nat.card_congr e.toEquiv).trans hG)
  have hsum := Nat.pow_right_injective Nat.prime_two.one_lt (show 2 ^ (d + k) = 2 ^ 7 from hdcard)
  have hd : d = 5 := by omega
  subst d
  subst k
  exact ⟨b, hb, ⟨e⟩⟩

private def spectralKernelSumEval (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  Higman.gaussProduct D k + ∑ f : Fin d,
    let s := max f.val ((d - f.val) / 2)
    min (Higman.glCard d)
      (Higman.gaussProduct d f * (2 ^ (f.val * (d - f.val)) * Higman.glCard (d - f.val))) *
      min (Higman.gaussProduct D k) (2 ^ (k * (d * (s + 1) / 2)))

private theorem quadraticKernelSumBound_le_spectralEval (d k : ℕ) :
    Higman.quadraticKernelSumBound d k ≤ spectralKernelSumEval d k := by
  unfold spectralKernelSumEval Higman.quadraticKernelSumBound Higman.quadraticNonidentityKernelBound
  simp only [Higman.gaussProduct_eq_gaussCard]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro f _
  apply Nat.mul_le_mul_left
  exact min_le_min_left _ (min_le_right _ _)

open Classical in
private theorem classCount_le_finite_image {α : Type} (P : FiniteGrp.{0} → Prop) (Q : α → Prop)
    (n : ℕ) (model : α → Quotient (isIsomorphicSetoid FiniteGrp.{0})) (s : Finset α)
    (hs : ∀ a, Q a → a ∈ s)
    (hG : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → ∃ a, Q a ∧ model a = cls G) :
    gWith P n ≤ (s.image model).card := by
  have hcover : classesWith P n ⊆ ↑(s.image model) := by
    rintro _ ⟨G, ⟨hcard, hp⟩, rfl⟩
    obtain ⟨a, ha, he⟩ := hG G hcard hp
    exact mem_coe.mpr (mem_image.mpr ⟨a, hs a ha, he⟩)
  exact (Set.ncard_le_ncard hcover (s.image model).finite_toSet).trans_eq (Set.ncard_coe_finset _)

private theorem order128_rankFive_higman_class (G : FiniteGrp.{0})
    (hcard : Nat.card G = 128) (h : Group.rank G = 5 ∧ Higman.HasCentralElementarySquares G) :
    ∃ b : Higman.Idx 5 → Fin 2 → ZMod 2, Higman.Spans b ∧ Higman.hclass 5 2 b = cls G := by
  obtain ⟨b, hb, ⟨e⟩⟩ := order128_rankFive_higman hcard h.1 h.2
  exact ⟨b, hb, (cls_eq_iff _ _).mpr ⟨e⟩⟩

open Classical in
private theorem order128_rankFive_centralElementarySquares_le :
    gWith (fun G => Group.rank G = 5 ∧ Higman.HasCentralElementarySquares G) 128 ≤ 42590 := by
  let B := ((Higman.spanning 5 2).image (Higman.hclass 5 2))
  have hBcover :
      gWith (fun G => Group.rank G = 5 ∧ Higman.HasCentralElementarySquares G) 128 ≤ B.card :=
    classCount_le_finite_image _ Higman.Spans 128 (Higman.hclass 5 2) (Higman.spanning 5 2)
      (fun _ hb => by simpa only [Higman.spanning, Finset.mem_filter, Finset.mem_univ, true_and] using hb)
      order128_rankFive_higman_class
  have hProd : B.card * Higman.glCard 5 ≤ spectralKernelSumEval 5 2 :=
    (Higman.spanning_classes_mul_glCard_eq_invariantKernelSum 5 2).le.trans
      ((Higman.quadraticInvariantKernelSum_le_split_bound 5 2).trans
        (quadraticKernelSumBound_le_spectralEval 5 2))
  have hnum : spectralKernelSumEval 5 2 / Higman.glCard 5 ≤ 42590 := by decide +kernel
  have hB := (Nat.div_le_div_right hProd).trans hnum
  rw [Nat.mul_div_cancel _ (by decide : 0 < Higman.glCard 5)] at hB
  exact hBcover.trans hB

/-- The third exponent-two layer of a rank-five group of order 128 has order at most two. -/
theorem order128_rankFive_nextLayer_card_le {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 128) (hr : Group.rank G = 5) :
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) ≤ 2 := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 7) hG
  obtain ⟨Z, hc, hZ, hZF, _⟩ := order128_rankFive_central_frattini_quotient hG hr
  let : Z.Normal := normal_of_le_center hc
  let q := QuotientGroup.mk' Z
  have hZR : Z ≤ R := hZF.trans (exponentTwoLayer_top_eq_frattini hp).ge
  have hRK : Nat.card (R.map q) = 2 := by
    have hprod := Z.relIndex_mul_card R
    rw [inf_eq_left.mpr hZR, hZ, order128_rankFive_layer_card hG hr] at hprod
    have hrel : Z.relIndex R = 2 := by omega
    have hrmap := relIndex_ker (K := R) (QuotientGroup.mk' Z)
    rw [QuotientGroup.ker_mk', hrel] at hrmap
    exact hrmap.symm
  have hcenter : R.map q ≤ center (G ⧸ Z) := normal_card_two_le_center _ hRK
  have hk : exponentTwoLayer (R.map q) = ⊥ := by
    apply bot_unique
    apply sup_le
    · apply commutator_le.mpr
      intro x hx y _
      have hxy : Commute x y := (mem_center_iff.mp (hcenter hx) y).symm
      exact Subgroup.mem_bot.mpr hxy.commutator_eq
    · apply normalClosure_le_normal
      rintro _ ⟨x, hx, rfl⟩
      have h := pow_card_eq_one' (x := (⟨x, hx⟩ : R.map q))
      rw [hRK] at h
      exact mem_bot.mpr (congrArg Subtype.val h)
  have hin : exponentTwoLayer R ≤ Z := by
    have hmap : (exponentTwoLayer R).map q ≤ ⊥ := by
      rw [exponentTwoLayer_map R q (QuotientGroup.mk'_surjective Z), hk]
    have hker : exponentTwoLayer R ≤ (QuotientGroup.mk' Z).ker := map_le_iff_le_comap.mp hmap
    rwa [QuotientGroup.ker_mk'] at hker
  exact (Subgroup.card_le_of_le hin).trans_eq hZ

/-- The order-128 groups of rank five with central Frattini subgroup
contribute at most 42782 classes. -/
theorem order128_rankFive_central_frattini_le :
    gWith (fun G => Group.rank G = 5 ∧ frattini G ≤ center G) 128 ≤ 42782 := by
  let A (G : FiniteGrp.{0}) := Group.rank G = 5 ∧ Higman.HasCentralElementarySquares G
  let B (G : FiniteGrp.{0}) := Group.rank G = 5 ∧ HasCentralSquaresOfThirdLayerOrder 1 G
  have h := Higman.gWith_le_sum_of_order_cover (fun b : Bool => if b then A else B)
    (P := fun G => Group.rank G = 5 ∧ frattini G ≤ center G) (n := 128) (by
      rintro G hG ⟨hr, hc⟩
      let R := exponentTwoLayer (⊤ : Subgroup G)
      let K := exponentTwoLayer R
      have hp : IsPGroup 2 G := IsPGroup.of_card (n := 7) hG
      have hcent : R ≤ center G := (exponentTwoLayer_top_eq_frattini hp).le.trans hc
      have hKle : Nat.card K ≤ 2 := order128_rankFive_nextLayer_card_le hG hr
      have hpos : 0 < Nat.card K := Nat.card_pos
      by_cases h1 : Nat.card K = 1
      · refine ⟨true, hr, ?_⟩
        have hs : closure (Set.range fun g : G => g ^ 2) ≤ R :=
          (closure_le _).mpr (by rintro _ ⟨g, rfl⟩; exact square_mem_exponentTwoLayer (mem_top g))
        refine ⟨hs.trans hcent, fun x => ?_⟩
        have hx : (x : G) ^ 2 ∈ K := square_mem_exponentTwoLayer (hs x.property)
        rw [K.eq_bot_of_card_eq h1, mem_bot] at hx
        exact Subtype.ext hx
      · exact ⟨false, hr, hcent, by change Nat.card K = 2; omega⟩)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false] at h
  have hB : gWith B 128 ≤ 192 := rank_centralSquares_thirdLayerTwo_classes_le 5 2
  exact h.trans (Nat.add_le_add order128_rankFive_centralElementarySquares_le hB)

end Erdos1160

/-- info: 'Erdos1160.order128_rankFive_central_frattini_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order128_rankFive_central_frattini_quotient

/-- info: 'Erdos1160.order128_rankFive_central_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order128_rankFive_central_frattini_le
