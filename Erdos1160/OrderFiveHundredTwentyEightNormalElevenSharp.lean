module

public import Erdos1160.NormalPrime

import Erdos1160.OrderSixtyNormalFive
import Erdos1160.PointwiseSix
import Erdos1160.RestrictedKernelCount
import Erdos1160.SplitActionCount

/-!
# A refined count for the normal order-eleven subgroup at order 528

When the complement has a nonnormal Sylow three subgroup, the normal
closure of that subgroup has index at most four. The action on the
order-eleven kernel factors through the quotient by this normal closure.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos1160

private abbrev Eleven := FiniteGrp.of (CyclicPrime 11)

private theorem card_eleven : Nat.card Eleven = 11 := by
  change Nat.card (Multiplicative (ZMod 11)) = 11
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem card_order_forty_eight_actions_on_eleven_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 48) : Nat.card (Q →* MulAut (CyclicPrime 11)) ≤ 16 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S : Sylow 3 Q := default
  have hS := sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 16) hQ (by decide)
  have hc : (Nat.card S).Coprime (11 - 1) := by rw [hS.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 11 (S : Subgroup Q) hc).trans_eq hS.2

private theorem card_order_forty_eight_nonnormal_three_actions_on_eleven_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 48) (hthree : ¬ HasNormalThree Q) :
    Nat.card (Q →* MulAut (CyclicPrime 11)) ≤ 4 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S : Sylow 3 Q := default
  have hS (P : Sylow 3 Q) : Nat.card P = 3 ∧ P.index = 16 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 16) hQ (by decide)
  let N := Subgroup.normalClosure (S : Set Q)
  have hSN : (S : Subgroup Q) ≤ N := Subgroup.subset_normalClosure
  have hsylow : 4 ≤ Nat.card (Sylow 3 Q) := by
    have hmod := card_sylow_modEq_one 3 Q
    change Nat.card (Sylow 3 Q) % 3 = 1 at hmod
    by_contra! hsmall
    have hone : Nat.card (Sylow 3 Q) = 1 := by omega
    let : Subsingleton (Sylow 3 Q) := Finite.card_le_one_iff_subsingleton.1 hone.le
    exact hthree ⟨S, S.normal_of_subsingleton, (hS S).1⟩
  have hN : 8 ≤ Nat.card N := by
    have hcount := sylow_card_mul_pred_le_card_orderOf (fun P => (hS P).1)
    have hmem (x : Q) (hx : orderOf x = 3) : x ∈ N := by
      let X := Subgroup.zpowers x
      have hX : Nat.card X = 3 := (Nat.card_zpowers x).trans hx
      let P : Sylow 3 Q := Sylow.ofCard X (by rw [hX, hQ]; decide +kernel)
      have hxP : x ∈ P := Subgroup.mem_zpowers x
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq Q S P
      have hPN : (P : Subgroup Q) ≤ N := by
        rw [← ha, Sylow.coe_subgroup_smul]
        rintro _ ⟨y, hy, rfl⟩
        exact (inferInstance : N.Normal).conj_mem y (hSN hy) a
      exact hPN hxP
    let f (x : {x : Q // orderOf x = 3}) : N := ⟨x, hmem x x.property⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : N => (z : Q)) h)
    have hc := Nat.card_le_card_of_injective f hf
    omega
  have hindex : N.index ≤ 4 := by
    have hdvd : N.index ∣ 16 := (hS S).2 ▸ Subgroup.index_dvd_of_le hSN
    have hmul := N.card_mul_index.trans hQ
    have hlt : N.index < 8 := by
      by_contra! h
      have hh := Nat.mul_le_mul hN h
      omega
    interval_cases h : N.index
    all_goals first | decide | norm_num [h] at hdvd
  let : Finite (MulAut (CyclicPrime 11)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 11) => (e : CyclicPrime 11 → CyclicPrime 11)) DFunLike.coe_injective
  let : Finite ((Q ⧸ N) →* MulAut (CyclicPrime 11)) := Finite.of_injective
    (fun φ : (Q ⧸ N) →* MulAut (CyclicPrime 11) => (φ : (Q ⧸ N) → MulAut (CyclicPrime 11)))
    DFunLike.coe_injective
  have hAut : Nat.card (MulAut (CyclicPrime 11)) = 10 := by
    rw [IsCyclic.card_mulAut]
    change (Nat.card Eleven).totient = 10
    rw [card_eleven, Nat.totient_prime (by decide : Nat.Prime 11)]
  have hkill (φ : Q →* MulAut (CyclicPrime 11)) : N ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    let y : S := ⟨x, hx⟩
    have hdS : orderOf (φ x) ∣ 3 := (hS S).1 ▸
      (orderOf_map_dvd (φ.comp (S : Subgroup Q).subtype) y).trans (orderOf_dvd_natCard y)
    have hdAut : orderOf (φ x) ∣ 10 := hAut ▸ orderOf_dvd_natCard (φ x)
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 10) hdS hdAut))
  let lift (φ : Q →* MulAut (CyclicPrime 11)) := QuotientGroup.lift N φ (hkill φ)
  have hlift : Function.Injective lift := by
    intro φ ψ h
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun h ((QuotientGroup.mk' N) x)
  calc
    _ ≤ Nat.card ((Q ⧸ N) →* MulAut (CyclicPrime 11)) := Nat.card_le_card_of_injective lift hlift
    _ ≤ Nat.card (Q ⧸ N) := card_actions_on_prime_le 11 (Q ⧸ N)
    _ ≤ 4 := N.index_eq_card ▸ hindex

private theorem gWith_order_forty_eight_nonnormal_three_le :
    gWith (fun Q => ¬ HasNormalThree Q) 48 ≤ 21 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := classesWith (fun Q => HasNormalSylowTwo Q ∧ ¬ HasNormalThree Q) 48
  let B := classesWith HasSymmetricFourQuotientWithKernelTwo 48
  have hcover : classesWith (fun Q => ¬ HasNormalThree Q) 48 ⊆ A ∪ B := by
    rintro _ ⟨Q, ⟨hQ, hthree⟩, rfl⟩
    rcases order_forty_eight_sylow_cases hQ with h | ⟨S, hS, hcard⟩ | h
    · exact (hthree h).elim
    · have hsylow : Nat.card S = 2 ^ (Nat.card Q).factorization 2 := by
        rw [hQ, hcard]
        decide +kernel
      exact Or.inl ⟨Q, ⟨hQ, ⟨Sylow.ofCard S hsylow, hS⟩, hthree⟩, rfl⟩
    · exact Or.inr ⟨Q, ⟨hQ, h⟩, rfl⟩
  have hA : A.ncard ≤ 17 := normal_sylow_two_nonnormal_three_forty_eight_classes_le g_sixteen_le_fourteen
  have hB : B.ncard ≤ 4 := symmetric_four_quotient_classes_le
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 21 := Nat.add_le_add hA hB

private theorem gWith_order_five_hundred_twenty_eight_split_le (Q : FiniteGrp.{0}) (C : ℕ)
    (hQ : Nat.card (Q →* MulAut (CyclicPrime 11)) ≤ C) :
    gWith (HasSplitPresentation Eleven Q) 528 ≤ C := by
  let : Finite (MulAut Eleven) := Finite.of_injective
    (fun e : MulAut Eleven => (e : Eleven → Eleven)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Eleven) := Finite.of_injective
    (fun φ : Q →* MulAut Eleven => (φ : Q → MulAut Eleven)) DFunLike.coe_injective
  exact gWith_split_le_of_representatives Eleven Q 528 C
    ⟨Q →* MulAut Eleven, inferInstance, id, hQ, fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩

/-- At most 756 groups of order 528 have a normal subgroup of order eleven. -/
theorem gWith_normal_eleven_order_five_hundred_twenty_eight_le_seven_hundred_fifty_six :
    gWith (HasNormalPrime 11) 528 ≤ 756 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let F (R : FiniteGrp.{0} → Prop) (G : FiniteGrp.{0}) :=
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 48 ∧ R Q ∧ HasSplitPresentation Eleven Q G
  have htransport (Q Q' G : FiniteGrp.{0}) (e : Q' ≃* Q) :
      HasSplitPresentation Eleven Q G → HasSplitPresentation Eleven Q' G := by
    rintro ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl Eleven) e.symm)⟩⟩
  have h₁ : gWith (F HasNormalThree) 528 ≤ 42 * 16 := by
    apply (gWith_by_restricted_kernel_le HasNormalThree (HasSplitPresentation Eleven) 48 528 16
      htransport (fun Q hQ _ => gWith_order_five_hundred_twenty_eight_split_le Q 16
        (card_order_forty_eight_actions_on_eleven_le Q hQ))).trans
    exact Nat.mul_le_mul_right 16 normal_three_forty_eight_classes_le
  have h₂ : gWith (F (fun Q => ¬ HasNormalThree Q)) 528 ≤ 21 * 4 := by
    apply (gWith_by_restricted_kernel_le (fun Q => ¬ HasNormalThree Q)
      (HasSplitPresentation Eleven) 48 528 4 htransport
      (fun Q hQ hthree => gWith_order_five_hundred_twenty_eight_split_le Q 4
        (card_order_forty_eight_nonnormal_three_actions_on_eleven_le Q hQ hthree))).trans
    exact Nat.mul_le_mul_right 4 gWith_order_forty_eight_nonnormal_three_le
  let A := classesWith (F HasNormalThree) 528
  let B := classesWith (F (fun Q => ¬ HasNormalThree Q)) 528
  have hcover : classesWith (HasNormalPrime 11) 528 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, N, hNor, hN⟩, rfl⟩
    let : N.Normal := hNor
    have hidx : N.index = 48 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    let Q := FiniteGrp.of K
    have hQ : Nat.card Q = 48 := hK.symm.index_eq_card.symm.trans hidx
    let eN : N ≃* Eleven := mulEquivOfPrimeCardEq hN card_eleven
    have hsplit : HasSplitPresentation Eleven Q G := by
      change ∃ φ : K →* MulAut Eleven, Nonempty (G ≃* Eleven ⋊[φ] K)
      exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hK).symm.trans
        (SemidirectProduct.congr' eN (MulEquiv.refl K))⟩⟩
    by_cases h : HasNormalThree Q
    · exact Or.inl ⟨G, ⟨hG, Q, hQ, h, hsplit⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, Q, hQ, h, hsplit⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 756 := Nat.add_le_add h₁ h₂

/-- Normality of the Sylow eleven subgroup gives a refined count for all groups of order 528. -/
theorem g_five_hundred_twenty_eight_le_seven_hundred_fifty_six_of_normal_eleven
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = 528 → HasNormalPrime 11 G) :
    g 528 ≤ 756 := by
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 528} ⊆ classesWith (HasNormalPrime 11) 528 := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, h G hG⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
    gWith_normal_eleven_order_five_hundred_twenty_eight_le_seven_hundred_fifty_six

end Erdos1160

/--
info: 'Erdos1160.g_five_hundred_twenty_eight_le_seven_hundred_fifty_six_of_normal_eleven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_twenty_eight_le_seven_hundred_fifty_six_of_normal_eleven
