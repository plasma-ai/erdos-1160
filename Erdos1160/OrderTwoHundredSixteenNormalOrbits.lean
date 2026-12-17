module

public import Erdos1160.OrderOneHundredEightNormalCount
import all Erdos1160.OrderOneHundredEightNormalBound
import Erdos1160.OrderEightActionCount
import Erdos1160.OrderEightEncoding
import all Erdos1160.OrderTwoHundredSixteenSylowActionCover
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# The normal Sylow three case at order two hundred sixteen

Schur-Zassenhaus splits a normal order-twenty-seven subgroup over one of
five groups of order eight. For each kernel, the action may be conjugated
into a Sylow two subgroup of its automorphism group. The elementary
abelian kernel is the only class of Frattini dimension three.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

/-- At most 532 classes of groups of order 216 have a normal subgroup of order 27. -/
theorem g_two_hundred_sixteen_normal_three_le_532 :
    gWith HasNormalOrderTwentySeven 216 ≤ 532 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 27}
  let : Fintype X := (classes_finite 27).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 27 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let y : X := ⟨cls elementaryTernaryTwentySeven, elementaryTernaryTwentySeven,
    elementaryTernaryTwentySeven_card, rfl⟩
  have hy (x : X) : Nonempty (P x ≃* elementaryTernaryTwentySeven) ↔ x = y := by
    rw [← cls_eq_iff, hcls x]
    change x.val = y.val ↔ x = y
    exact Subtype.ext_iff.symm
  let (x : X) : Finite (MulAut (P x)) :=
    Finite.of_injective (fun e : MulAut (P x) => (e : P x → P x)) DFunLike.coe_injective
  let S (x : X) : Sylow 2 (MulAut (P x)) := default
  choose A hA model hcard hnon hmodel using fun x : X =>
    order_eight_action_models_of_order_twenty_seven (hp x) (S x)
  let (x : X) : Finite (A x) := hA x
  let F (s : Σ x : X, A x) := cls (model s.1 s.2)
  have hsub : classesWith HasNormalOrderTwentySeven 216 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, N, hN, hcard⟩, rfl⟩
    let : N.Normal := hN
    have hindex : N.index = 8 := by
      have h := N.card_mul_index
      rw [hcard, hG] at h
      omega
    have hcop : Nat.Coprime (Nat.card N) N.index := by rw [hcard, hindex]; decide
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hKcard : Nat.card K = 8 := hK.symm.index_eq_card.symm.trans hindex
    obtain ⟨i, ⟨v⟩⟩ := order_eight_encoded_models K hKcard
    let x : X := ⟨cls (FiniteGrp.of N), FiniteGrp.of N, hcard, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff (FiniteGrp.of N) (P x)).mp (hcls x).symm
    have hSplit : ∃ φ : OrderEightParent i →* MulAut (P x),
        Nonempty (G ≃* P x ⋊[φ] OrderEightParent i) :=
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hK).symm.trans (SemidirectProduct.congr' u v)⟩⟩
    obtain ⟨φ, ⟨e⟩⟩ := hSplit
    have h2 : IsPGroup 2 (OrderEightParent i) := IsPGroup.of_card (n := 3) (by
      change Nat.card (Fin 8) = 2 ^ 3
      rw [Nat.card_fin]
      decide)
    obtain ⟨ψ, ⟨w⟩⟩ := semidirect_has_sylow_action h2 (S x) φ
    obtain ⟨j, ⟨v⟩⟩ := hmodel x i ψ
    exact ⟨⟨x, j⟩, (cls_eq_iff _ _).mpr ⟨((e.trans w).trans v).symm⟩⟩
  have hSize (x : X) : Nat.card (A x) ≤ 65 + if x = y then 207 else 0 := by
    by_cases hx : x = y
    · rw [ite_eq_left hx]
      exact hcard x
    · rw [ite_eq_right hx, add_zero]
      exact hnon x fun he => hx ((hy x).mp he)
  have hCard : Fintype.card X = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact g_twenty_seven
  calc
    gWith HasNormalOrderTwentySeven 216 ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ x : X, (65 + if x = y then 207 else 0) := Finset.sum_le_sum fun x _ => hSize x
    _ = 532 := by simp [Finset.sum_add_distrib, hCard]

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_sixteen_normal_three_le_532' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_sixteen_normal_three_le_532
