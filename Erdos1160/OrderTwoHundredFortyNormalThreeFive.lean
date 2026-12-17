module

public import Erdos1160.OrderFortyEightNormalThreeModels
import all Erdos1160.OrderEightyNormalFive
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Order 240 with both normal odd Sylow subgroups

After splitting off the subgroup of order five, a binary mark specifies
its complement of order forty-eight. An action of the complement on the
order-five kernel is determined by its restriction to the abelianization
of the Sylow two subgroup.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem complement_has_normal_three (G : FiniteGrp.{0}) (N K : Subgroup G)
    (hG : Nat.card G = 240) (h3 : HasNormalPrime 3 G) (hNn : N.Normal)
    (hN : Nat.card N = 5) (hC : N.IsComplement' K) : HasNormalThree (FiniteGrp.of K) := by
  obtain ⟨A, hAn, hA⟩ := h3
  let : N.Normal := hNn
  let e := (SemidirectProduct.mulEquivSubgroup hC).symm
  let π : G →* K := SemidirectProduct.rightHom.comp e.toMonoidHom
  have hπ : Function.Surjective π := SemidirectProduct.rightHom_surjective.comp e.surjective
  have hK : Nat.card K = 48 := by
    have h := N.card_mul_index
    rw [hN, hG, hC.symm.index_eq_card] at h
    omega
  have hker : Nat.card π.ker = 5 := by
    have h := Subgroup.card_ker_mul_card_range π
    rw [MonoidHom.range_eq_top.mpr hπ, Subgroup.card_top, hK, hG] at h
    omega
  have hd : Disjoint A π.ker := Subgroup.disjoint_of_coprime_natCard (by rw [hA, hker]; decide)
  have hinj : Function.Injective (π.comp A.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply bot_unique
    intro x hx
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Subgroup.disjoint_def.mp hd x.property hx)
  refine ⟨A.map π, hAn.map π hπ, ?_⟩
  change Nat.card (A.map π) = 3
  have hmap : (π.comp A.subtype).range = A.map π := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  exact (congrArg (fun H : Subgroup K => Nat.card H) hmap.symm).trans
    ((Nat.card_congr (MonoidHom.ofInjective hinj).symm.toEquiv).trans hA)

private theorem restrict_to_sylow_two_injective {P : Type} [Group P]
    (ψ : P →* MulAut (CyclicPrime 3)) :
    Function.Injective (fun f : (CyclicPrime 3 ⋊[ψ] P) →* MulAut (CyclicPrime 5) =>
      f.comp SemidirectProduct.inr) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hAut : Nat.card (MulAut (CyclicPrime 5)) = 4 := by
    rw [IsCyclic.card_mulAut, show Nat.card (CyclicPrime 5) = 5 by simp [CyclicPrime],
      Nat.totient_prime Nat.prime_five]
  have hkill (f : (CyclicPrime 3 ⋊[ψ] P) →* MulAut (CyclicPrime 5)) (a : CyclicPrime 3) :
      f (SemidirectProduct.inl a) = 1 := by
    let f' := f.comp SemidirectProduct.inl
    have ha : orderOf (f' a) ∣ 3 := (orderOf_map_dvd f' a).trans (by
      simpa [CyclicPrime] using orderOf_dvd_natCard a)
    have hf' : orderOf (f' a) ∣ 4 := hAut ▸ orderOf_dvd_natCard (f' a)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 4) ha hf')
  intro f g h
  apply SemidirectProduct.hom_ext _ h
  exact MonoidHom.ext fun a => (hkill f a).trans (hkill g a).symm

private def orderFortyEightActionWeight (j : Fin 42) : ℕ :=
  if ∀ a b : Fin 16, orderSixteenRepMul j a b = orderSixteenRepMul j b a then 16 else 8

private theorem orderFortyEightActionWeight_sum : ∑ j : Fin 42, orderFortyEightActionWeight j = 432 := by
  decide +kernel

private theorem card_actions_on_five_of_marked_sixteen_le (j : Fin 42) :
    Nat.card (OrderSixteenMarkedRep j →* MulAut (CyclicPrime 5)) ≤ orderFortyEightActionWeight j := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P := OrderSixteenMarkedRep j
  have hP : Nat.card P = 16 := Nat.card_fin 16
  unfold orderFortyEightActionWeight
  split_ifs with hc
  · exact (card_actions_on_prime_le 5 P).trans_eq hP
  · have hn : commutator P ≠ ⊥ := by
      intro h
      have hcomm := (commutator_eq_bot_iff P).mp h
      apply hc
      intro a b
      exact @mul_comm' (Fin 16) (orderSixteenRepGroup j).toMul hcomm a b
    have hN : 2 ≤ Nat.card (commutator P) := by
      have hp := Nat.card_pos (α := commutator P)
      have h1 := mt Subgroup.card_eq_one.mp hn
      omega
    have hi : (commutator P).index ≤ 8 := by
      have h := (commutator P).card_mul_index
      rw [hP] at h
      have hm := Nat.mul_le_mul_right (commutator P).index hN
      omega
    let : IsMulCommutative (MulAut (CyclicPrime 5)) :=
      { is_comm := ⟨fun x y => automorphism_five_mulEquiv_four.injective (by
          rw [map_mul, map_mul, mul_comm])⟩ }
    let : Finite (Abelianization P) := by
      change Finite (P ⧸ commutator P)
      infer_instance
    calc
      _ = Nat.card (Abelianization P →* MulAut (CyclicPrime 5)) := Nat.card_congr (Abelianization.lift (G := P))
      _ ≤ Nat.card (Abelianization P) := card_actions_on_prime_le 5 (Abelianization P)
      _ = (commutator P).index := (commutator P).index_eq_card.symm
      _ ≤ 8 := hi

/-- At most 432 classes of order 240 have normal Sylow three and five subgroups. -/
theorem gWith_order240_normal_three_five_le :
    gWith (fun G => HasNormalPrime 3 G ∧ HasNormalPrime 5 G) 240 ≤ 432 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Finite (MulAut (CyclicPrime 5)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 5) => (e : CyclicPrime 5 → CyclicPrime 5)) DFunLike.coe_injective
  let (j : Fin 42) : Finite (OrderSixteenMarkedRep j →* MulAut (CyclicPrime 5)) := Finite.of_injective
    (fun f : OrderSixteenMarkedRep j →* MulAut (CyclicPrime 5) =>
      (f : OrderSixteenMarkedRep j → MulAut (CyclicPrime 5))) DFunLike.coe_injective
  let (j : Fin 42) : Finite (OrderFortyEightThreeModel j →* MulAut (CyclicPrime 5)) :=
    Finite.of_injective _ (restrict_to_sylow_two_injective (orderFortyEightModelAction j))
  let (T : Type) [Group T] [Finite T] (φ : T →* MulAut (CyclicPrime 5)) :
      Finite (CyclicPrime 5 ⋊[φ] T) := Finite.of_equiv (CyclicPrime 5 × T) SemidirectProduct.equivProd.symm
  let I := Σ j : Fin 42, OrderFortyEightThreeModel j →* MulAut (CyclicPrime 5)
  let code (t : I) := cls (FiniteGrp.of (CyclicPrime 5 ⋊[t.2] OrderFortyEightThreeModel t.1))
  have hcover : classesWith (fun G => HasNormalPrime 3 G ∧ HasNormalPrime 5 G) 240 ⊆ Set.range code := by
    rintro c ⟨G, ⟨hG, h3, N, hNn, hN⟩, hc⟩
    let : N.Normal := hNn
    have hi : N.index = 48 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime (by rw [hN, hi]; decide)
    have h48 : Nat.card K = 48 := hK.symm.index_eq_card.symm.trans hi
    obtain ⟨j, ⟨eK⟩⟩ := order_forty_eight_three_models (FiniteGrp.of K) h48
      (complement_has_normal_three G N K hG h3 hNn hN hK)
    let eN : N ≃* CyclicPrime 5 := mulEquivOfPrimeCardEq hN (by simp [CyclicPrime])
    have hnormalizes : K ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
    let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
    let ψ := (MulAut.congr eN).toMonoidHom.comp (φ.comp eK.symm.toMonoidHom)
    let e := (SemidirectProduct.mulEquivSubgroup hK).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN eK)
    refine ⟨⟨j, ψ⟩, ?_⟩
    exact ((cls_eq_iff (FiniteGrp.of (CyclicPrime 5 ⋊[ψ] OrderFortyEightThreeModel j)) G).2 ⟨e.symm⟩).trans hc
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ j : Fin 42, Nat.card (OrderFortyEightThreeModel j →* MulAut (CyclicPrime 5)) := Nat.card_sigma
    _ ≤ ∑ j : Fin 42, orderFortyEightActionWeight j := Finset.sum_le_sum fun j _ =>
      (Nat.card_le_card_of_injective _ (restrict_to_sylow_two_injective (orderFortyEightModelAction j))).trans
        (card_actions_on_five_of_marked_sixteen_le j)
    _ = 432 := orderFortyEightActionWeight_sum

end Erdos1160
