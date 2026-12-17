module

public import Erdos1160.NormalPrime
import Erdos1160.SylowCore
import Erdos1160.OrderFortyEight
import Erdos1160.OrderFortyEightNormalTwo
import Erdos1160.OrderFortyEightNormalThree



/-!
# Actions of order-48 groups with nonnormal Sylow three on C5
-/

@[expose] public section

namespace Erdos1160

private theorem normal_closure_of_sylow_three_index_le_four {H : Type} [Group H] [Finite H]
    [Fact (Nat.Prime 3)] (hH : Nat.card H = 48) (hn : ¬ HasNormalThree (FiniteGrp.of H))
    (A : Sylow 3 H) (hA : Nat.card A = 3) :
    (Subgroup.normalClosure (A : Set H)).index ≤ 4 := by
  change ¬ ∃ N : Subgroup H, N.Normal ∧ Nat.card N = 3 at hn
  let N := Subgroup.normalClosure (A : Set H)
  let : N.Normal := Subgroup.normalClosure_normal
  have hAN : (A : Subgroup H) ≤ N := Subgroup.subset_normalClosure
  have h3 : 3 ∣ Nat.card N := hA ▸ Subgroup.card_dvd_of_le hAN
  have hd : Nat.card N ∣ 48 := hH ▸ N.card_subgroup_dvd_card
  have hcases : ∀ n : Fin 49, 3 ∣ n.val → n.val ∣ 48 →
      n.val = 3 ∨ n.val = 6 ∨ 12 ≤ n.val := by decide +kernel
  have hbound := Nat.le_of_dvd (by decide : 0 < 48) hd
  have hN : 12 ≤ Nat.card N := by
    rcases hcases ⟨Nat.card N, by omega⟩ h3 hd with h | h | h
    · exact (hn ⟨N, inferInstance, h⟩).elim
    · let B : Sylow 3 N := default
      obtain ⟨hB, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul B
        (a := 1) (k := 2) h (by decide)
      let : (B : Subgroup N).Characteristic :=
        B.characteristic_of_normal (Subgroup.normal_of_index_eq_two hi)
      exact (hn ⟨(B : Subgroup N).map N.subtype, inferInstance,
        (Subgroup.card_map_of_injective N.subtype_injective).trans hB⟩).elim
    · exact h
  have hc := N.card_mul_index
  rw [hH] at hc
  change N.index ≤ 4
  by_contra! hi
  have hmul := Nat.mul_le_mul hN hi
  omega

/-- When a group of order 48 has nonnormal Sylow three, its actions on
the cyclic group of order five factor through a quotient of order at most four. -/
theorem card_actions_of_order_forty_eight_on_five_le_four (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 48) (hn : ¬ HasNormalThree (FiniteGrp.of H)) :
    Nat.card (H →* MulAut (CyclicPrime 5)) ≤ 4 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hAut : Nat.card (MulAut (CyclicPrime 5)) = 4 := by
    rw [IsCyclic.card_mulAut, show Nat.card (CyclicPrime 5) = 5 by simp [CyclicPrime],
      Nat.totient_prime Nat.prime_five]
  let A : Sylow 3 H := default
  have hA : Nat.card A = 3 := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul A
      (a := 1) (k := 16) hH (by decide)).1
  let N := Subgroup.normalClosure (A : Set H)
  have hi : N.index ≤ 4 := normal_closure_of_sylow_three_index_le_four hH hn A hA
  have hkill (φ : H →* MulAut (CyclicPrime 5)) : N ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    let a : A := ⟨x, hx⟩
    have hdA : orderOf (φ x) ∣ 3 := hA ▸
      (orderOf_map_dvd (φ.comp (A : Subgroup H).subtype) a).trans (orderOf_dvd_natCard a)
    have hdAut : orderOf (φ x) ∣ 4 := hAut ▸ orderOf_dvd_natCard (φ x)
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 4) hdA hdAut))
  let lift (φ : H →* MulAut (CyclicPrime 5)) := QuotientGroup.lift N φ (hkill φ)
  have hinj : Function.Injective lift := by
    intro f h he
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun he ((QuotientGroup.mk' N) x)
  let : Finite (MulAut (CyclicPrime 5)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 5) => (e : CyclicPrime 5 → CyclicPrime 5)) DFunLike.coe_injective
  let : Finite ((H ⧸ N) →* MulAut (CyclicPrime 5)) := Finite.of_injective
    (fun f : (H ⧸ N) →* MulAut (CyclicPrime 5) => (f : (H ⧸ N) → MulAut (CyclicPrime 5)))
    DFunLike.coe_injective
  calc
    _ ≤ Nat.card ((H ⧸ N) →* MulAut (CyclicPrime 5)) := Nat.card_le_card_of_injective lift hinj
    _ ≤ Nat.card (H ⧸ N) := card_actions_on_prime_le 5 (H ⧸ N)
    _ = N.index := N.index_eq_card.symm
    _ ≤ 4 := hi

/-- At most 21 classes of order 48 have a nonnormal Sylow three subgroup. -/
theorem gWith_order48_nonnormal_three_le : gWith (fun G => ¬ HasNormalThree G) 48 ≤ 21 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 48
  let B := classesWith HasSymmetricFourQuotientWithKernelTwo 48
  have hsub : classesWith (fun G => ¬ HasNormalThree G) 48 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, hno⟩, rfl⟩
    rcases order_forty_eight_sylow_cases hG with h | ⟨N, hN, hcard⟩ | h
    · exact (hno h).elim
    · have hp : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by rw [hG, hcard]; decide +kernel
      exact Or.inl ⟨G, ⟨hG, ⟨Sylow.ofCard N hp, hN⟩, hno⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub ((classesWith_finite _ 48).union (classesWith_finite _ 48))).trans
    ((Set.ncard_union_le A B).trans
      (Nat.add_le_add (normal_sylow_two_nonnormal_three_forty_eight_classes_le g_sixteen_le_fourteen)
        symmetric_four_quotient_classes_le))

end Erdos1160
