module

public import Erdos1160.NormalPrime
public import Erdos1160.SplitActionCount
import Erdos1160.OrderSixteenPrimeActions
import Erdos1160.OrderTwentySeven
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order three hundred fifty-one

A nonnormal Sylow thirteen subgroup is self-normalizing, so transfer
gives a normal complement of order twenty-seven. The automorphism group
of that complement has at most one factor of thirteen in its order.
-/

@[expose] public section

namespace Erdos1160

private theorem card_thirteen : Nat.card (CyclicPrime 13) = 13 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- A group of order twenty-seven has no second factor of thirteen in its
automorphism group order. -/
theorem thirteen_sq_not_dvd_card_mulAut_order_twenty_seven {P : Type*}
    [Group P] [Finite P] (hP : Nat.card P = 27) : ¬ 13 ^ 2 ∣ Nat.card (MulAut P) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply prime_sq_not_dvd_card_mulAut_of_fixed_divisor (p := 13) (by rw [hP]; decide)
    (by rw [hP]; decide)
  intro d hne hd hm
  rw [hP] at hd hm ⊢
  have hle : d ≤ 27 := Nat.le_of_dvd (by decide) hd
  change 27 % 13 = d % 13 at hm
  rcases (show d = 14 ∨ d = 27 by omega) with rfl | rfl
  · exact ((by decide : ¬ 14 ∣ 27) hd).elim
  · rfl

/-- A group of order three hundred fifty-one has a normal subgroup of order
thirteen or splits over a normal subgroup of order twenty-seven. -/
theorem order_three_hundred_fifty_one_normal_or_split {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 351) : (∃ P : Subgroup G, P.Normal ∧ Nat.card P = 13) ∨
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27 ∧
        ∃ φ : CyclicPrime 13 →* MulAut N, Nonempty (G ≃* N ⋊[φ] CyclicPrime 13) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := Classical.choice inferInstance
  have hP : Nat.card P = 13 ∧ P.index = 27 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 27) hG (by decide)
  have hd : Nat.card (Sylow 13 G) ∣ 27 := hP.2 ▸ P.card_dvd_index
  have hb := Nat.le_of_dvd (by decide : 0 < 27) hd
  have hm := card_sylow_modEq_one 13 G
  change Nat.card (Sylow 13 G) % 13 = 1 at hm
  have hcases : Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 27 := by
    rcases (show Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 14 ∨
      Nat.card (Sylow 13 G) = 27 by omega) with h | h | h
    · exact Or.inl h
    · rw [h] at hd
      exact ((by decide : ¬ 14 ∣ 27) hd).elim
    · exact Or.inr h
  rcases hcases with h | h
  · let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP.1⟩
  · let H := Subgroup.normalizer (P : Set G)
    have hindex : H.index = 27 := P.card_eq_index_normalizer.symm.trans h
    have hH := H.card_mul_index
    rw [hindex, hG] at hH
    have heq : (P : Subgroup G) = H :=
      Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [hP.1]; omega)
    let : IsCyclic P := isCyclic_of_prime_card hP.1
    have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
      rw [← heq]
      exact Subgroup.le_centralizer (H := (P : Subgroup G))
    let N := (MonoidHom.transferSylow P hcentral).ker
    have hcomp : N.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hcentral
    have hN : Nat.card N = 27 := hcomp.index_eq_card.symm.trans hP.2
    let eP := mulEquivOfPrimeCardEq hP.1 card_thirteen
    let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
      (SemidirectProduct.congr' (MulEquiv.refl N) eP)
    exact Or.inr ⟨N, inferInstance, hN, _, ⟨e⟩⟩

/-- There are at most 145 isomorphism classes of groups of order 351. -/
theorem g_three_hundred_fifty_one_le : g 351 ≤ 145 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let C := FiniteGrp.of (CyclicPrime 13)
  let A := classesWith (HasNormalPrime 13) 351
  let B := classesWith
    (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 27 ∧ HasSplitPresentation N C G) 351
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 351} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_three_hundred_fifty_one_normal_or_split hG with h | ⟨N, _, hN, φ, hφ⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, FiniteGrp.of N, hN, φ, hφ⟩, rfl⟩
  have hA : A.ncard ≤ 135 :=
    (normal_prime_classes_le 13 27 (by decide)).trans (Nat.mul_le_mul_left 27 g_twenty_seven_le_five)
  have hB : B.ncard ≤ 2 * 5 := by
    have hb := gWith_split_le_of_fixed_complement_bound C 27 351 2 (fun N hN => by
      apply gWith_split_le_of_representatives
      obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives (P := N) card_thirteen
        (thirteen_sq_not_dvd_card_mulAut_order_twenty_seven hN)
      exact ⟨Bool, inferInstance, fun b => if b then ψ else 1, by
        rw [Nat.card_eq_fintype_card, Fintype.card_bool], hψ⟩)
    exact hb.trans (by simpa only [mul_comm] using Nat.mul_le_mul_right 2 g_twenty_seven_le_five)
  have hfin : (A ∪ B).Finite := (classesWith_finite _ 351).union (classesWith_finite _ 351)
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add hA hB))

/-- info: 'Erdos1160.g_three_hundred_fifty_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_fifty_one_le

end Erdos1160
