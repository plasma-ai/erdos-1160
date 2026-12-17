module

public import Erdos1160.OrderSixtyFourLowRank
import all Erdos1160.OrderSixtyFourLowRank
import all Erdos1160.OrderSixtyFourLowRankCover

/-!
# Central quotients used to count groups of order 128

Any group of order 128 and rank at most six has a rank-preserving central
quotient of order 64. The checked order-64 root forests supply models for
such quotients of rank at most four.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A rank-preserving central quotient of an order-128 group. -/
theorem order_one_hundred_twenty_eight_central_frattini_quotient {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 128) (hr : Group.rank H ≤ 6) :
    ∃ Z : Subgroup H, ∃ hcenter : Z ≤ Subgroup.center H,
      letI := Subgroup.normal_of_le_center hcenter
      Nat.card Z = 2 ∧ Z ≤ frattini H ∧ Nat.card (H ⧸ Z) = 64 ∧
        Group.rank (H ⧸ Z) = Group.rank H := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 H := IsPGroup.of_card (show Nat.card H = 2 ^ 7 from hH)
  let F := frattini H
  have hFdiv : 2 ∣ Nat.card F := by
    obtain ⟨s, hs⟩ := (hP.to_subgroup F).exists_card_eq
    rcases s with _ | s
    · have hindex := F.card_mul_index
      rw [hs, pow_zero, one_mul, F.index_eq_card,
        card_frattini_quotient_two_pow_rank hP, hH] at hindex
      have hle : 2 ^ Group.rank H ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hr
      omega
    · rw [hs, pow_succ]
      exact dvd_mul_left 2 (2 ^ s)
  obtain ⟨Z, hZ, hcenter, hZF⟩ := exists_central_prime_le_normal hP F hFdiv
  let : Z.Normal := Subgroup.normal_of_le_center hcenter
  refine ⟨Z, hcenter, hZ, hZF, ?_, (rank_eq_rank_quotient_of_le_frattini Z hZF).symm⟩
  have hindex := Z.card_mul_index
  rw [hZ, Z.index_eq_card, hH] at hindex
  omega

/-- An order-64 group of rank at most four is isomorphic to a model at a
nonsplit root of the verified quotient charts. -/
theorem order_sixty_four_nonsplit_root_model {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 64) (hr : Group.rank G ≤ 4) :
    ∃ (i : Fin 90) (k : ℕ), order64ChartRank i = Group.rank G ∧
      k ∈ (order64OrbitChart i).nonsplitRoots ∧
      ∃ hf : IsCentralTwoCocycle (order64DecodedCocycle i k),
        Nonempty (centralTwoModel (order64DecodedCocycle i k) hf ≃* G) := by
  obtain ⟨Z, hcenter, hZ, _, hcard, hRank⟩ := order_sixty_four_central_frattini_quotient hG hr
  let : Z.Normal := Subgroup.normal_of_le_center hcenter
  obtain ⟨j, hj, hjeligible, ⟨v⟩⟩ := order_thirty_two_low_rank_chart_cover (G ⧸ Z) hcard (hRank.trans_le hr)
  obtain ⟨i, hi⟩ := order64_parent_rows_cover j hjeligible
  have hiRank : order64ChartRank i = Group.rank G := by rw [order64ChartRank, hi, hj, hRank]
  have v' : G ⧸ Z ≃* OrderSixtyFourParent i := by
    change G ⧸ Z ≃* OrderThirtyTwoRankModel (order64ParentIndex i)
    rw [hi]
    exact v
  let E := centralTwoExtensionOfQuotient Z hZ v'
  have hE : E.inl.range ≤ Subgroup.center G := by
    rw [centralTwoExtensionOfQuotient_range]
    exact hcenter
  obtain ⟨f, hf, hn, e, _⟩ := (order64GeneratorWords i).exists_normalized_coordinates E hE
  obtain ⟨k, hk⟩ := order64CocycleComplete i hf hn
  let C := FiniteGrp.of G
  let F := (order64OrbitChart i).forest
  let x : Fin F.stateCount := ⟨k.val, by rw [order64OrbitChart_state_count]; exact k.isLt⟩
  let covers (y : Fin F.stateCount) (_ : Unit) := ∃ (g : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2)
    (hg : IsCentralTwoCocycle g), OrderSixtyFourRealizes i y g ∧ cls (centralTwoModel g hg) = cls C
  have hx : covers x () := ⟨f, hf, ⟨hk, hn⟩, (cls_eq_iff _ _).2 ⟨e⟩⟩
  have hm (g : ℕ) (x y : Fin F.stateCount) (hg : g < F.generatorCount)
      (hxy : (order64OrbitChart i).step g x.val = y.val) : covers x () → covers y () := by
    rintro ⟨f, hf, hx, hcls⟩
    obtain ⟨f', hf', hy, a, u, ht⟩ := order64_forward_moves i g x y hg hxy f hf hx
    exact ⟨f', hf', hy, (centralTwoModel_class_eq_of_transport hf' hf ht).trans hcls⟩
  have hb : 0 < F.blockSize := by
    rw [(order64OrbitChart_dimensions i).2.2]
    decide
  obtain ⟨y, hy, g, hg, hreal, hcls⟩ := F.forward_covers (a := ())
    (order64OrbitChart i).root (order64OrbitChart i).step covers
    (fun t x y ht hxy _ => hm t x y ht hxy) hb (order64OrbitChart_checks i) hx
  have hroot : y.val ∈ (order64OrbitChart i).nonsplitRoots := by
    change (order64OrbitChart i).root y.val = true at hy
    simp only [OrderSixtyFourOrbitChart.root, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hy
    rcases hy with hzero | hroot
    · have hgzero : g = 0 := hreal.1.trans (hzero.symm ▸ order64DecodedCocycle_zero i)
      subst g
      obtain ⟨e⟩ := (cls_eq_iff _ _).mp hcls
      have hr' : Group.rank (centralTwoModel (0 : OrderSixtyFourParent i →
          OrderSixtyFourParent i → ZMod 2) hg) = Group.rank G := Group.rank_congr e
      have hQ : IsPGroup 2 (OrderSixtyFourParent i) := IsPGroup.of_card (n := 5)
        (by simpa using Nat.card_congr (order64ParentEquiv i))
      have hrQ : Group.rank (OrderSixtyFourParent i) = Group.rank G :=
        (orderThirtyTwoRankModel_rank (order64ParentIndex i)).trans hiRank
      have hsplit := centralTwoModel_rank_zero_ge hQ hg
      omega
    · exact hroot
  obtain ⟨he, -⟩ := hreal
  subst g
  exact ⟨i, y.val, hiRank, hroot, hg, (cls_eq_iff _ _).mp hcls⟩

/-- info: 'Erdos1160.order_sixty_four_nonsplit_root_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_sixty_four_nonsplit_root_model

end Erdos1160
