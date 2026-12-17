module

public import Erdos1160.OrderFourHundredFiftyActions
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.Order144NormalNine
import all Erdos1160.OrderNineAlternatingAction
import all Erdos1160.OrderOneHundredEightNormalBound
import Erdos1160.OrderOneHundredFortySeven
import all Erdos1160.OrderTwoHundredSixteenNormal
import all Erdos1160.PrimeFrattini
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.KleinOddActionBound
import Erdos1160.OrderEightyOne
import Erdos1160.OrderFourAndSix
import Erdos1160.TernarySylowTwoWreath

/-!
# Action bounds at order 324

The normal Sylow three family uses the cyclic and elementary order-four
complements. An elementary order-27 kernel with alternating quotient is
counted by restricting the action to the Klein subgroup and a Sylow
three subgroup of the quotient.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Four := Multiplicative (ZMod 4)
private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev TernaryThree := Multiplicative (Fin 3 → ZMod 3)

private theorem card_square_one_sylow_two_order_eighty_one_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 81) [Fact (Nat.Prime 2)] (S : Sylow 2 (MulAut N)) :
    Nat.card {s : S // s ^ 2 = 1} ≤ 52 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hN3 : IsPGroup 3 N := IsPGroup.of_card (n := 4) hN
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hN3
  have hdvd := prime_frattini_dimension_dvd_card e
  rw [show Nat.card N = 3 ^ 4 from hN] at hdvd
  have hd := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdvd
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding (by decide : 3 ≠ 2) hN3 S e
  exact (card_square_one_le_of_injective f hf).trans
    (card_sylow_two_ternary_sq_eq_one_le_of_dim_le_four hd T)

private theorem card_sylow_two_order_eighty_one_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 81) [Fact (Nat.Prime 2)] (S : Sylow 2 (MulAut N)) :
    Nat.card S ≤ 512 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply card_sylow_mulAut_le_of_prime_power (p := 3) (a := 4) (by decide) hN S
  intro d hd
  rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
  interval_cases d <;> decide +kernel

private theorem gWith_order_three_hundred_twenty_four_normal_three_pair_le
    (N Q : FiniteGrp.{0}) (hN : Nat.card N = 81) (hQ : Nat.card Q = 4) :
    gWith (HasSplitPresentation N Q) 324 ≤ 2704 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hQ₂ : IsPGroup 2 Q := IsPGroup.of_card (n := 2) hQ
  let S : Sylow 2 (MulAut N) := default
  rcases order_four_models Q hQ with h | h
  · obtain ⟨e⟩ := h
    have hr : Group.rank Q ≤ 1 := (Group.rank_congr e).trans_le (cyclic_prime_rank_le_one 4)
    exact (gWith_split_le_of_sylow_aut N Q 324 512 1 hQ₂ hr S
      (card_sylow_two_order_eighty_one_le N hN S) (by decide)).trans (by decide)
  · obtain ⟨e⟩ := h
    have hsq (x : Q) : x ^ 2 = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      exact (by decide +kernel : ∀ y : Klein, y ^ 2 = 1) (e x)
    have hr := rank_le_two_of_card_prime_sq Nat.prime_two hQ
    let : Finite (MulAut N) := Finite.of_injective
      (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
    let : Finite (Q →* S) := Finite.of_injective
      (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
    apply gWith_split_le_of_representatives N Q 324 2704
    refine ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp, ?_, exists_sylow_action_representatives hQ₂ S⟩
    exact (card_square_one_action_hom_le hsq).trans
      ((Nat.pow_le_pow_left (card_square_one_sylow_two_order_eighty_one_le N hN S) _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 52) hr))

private theorem card_mulAut_ternary_three_le : Nat.card (MulAut TernaryThree) ≤ 11232 := by
  let V := Fin 3 → ZMod 3
  let g := (Matrix.GeneralLinearGroup.toLin (n := Fin 3) (R := ZMod 3)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) V)
  let f := g.symm.toMonoidHom.comp (primeMulAutToLinearEquiv 3 3)
  have h := Nat.card_le_card_of_injective f
    (g.symm.injective.comp (primeMulAutToLinearEquiv_injective 3 3))
  rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card] at h
  exact h.trans (by decide +kernel)

/-- The normal Sylow three family at order 324 has at most 2498496 classes. -/
theorem gWith_order_three_hundred_twenty_four_normal_three_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) 324 ≤ 2498496 := by
  let R (G : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 81 ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 4 ∧ True ∧ HasSplitPresentation N Q G
  have hcover : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) 324
      ⊆ classesWith R 324 := by
    rintro _ ⟨G, ⟨hG, N, hNn, hN⟩, rfl⟩
    let : N.Normal := hNn
    have hidx : N.index = 4 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q, hQ.symm.index_eq_card.symm.trans hidx,
      trivial, _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩
  have hR := gWith_split_le_of_kernel_and_complement_bounds 81 4 324 2704
    (fun _ => True) (fun _ _ _ _ => trivial)
    (fun N Q hN hQ _ => gWith_order_three_hundred_twenty_four_normal_three_pair_le N Q hN hQ)
  rw [g_four] at hR
  exact (Set.ncard_le_ncard hcover (classesWith_finite R 324)).trans
    (hR.trans (Nat.mul_le_mul_right _ g_eighty_one_le))

/-- An elementary ternary kernel with alternating quotient contributes at most
1617408 split classes at order 324. -/
theorem gWith_order_three_hundred_twenty_four_elementary_split_le :
    gWith (HasSplitPresentation (FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3)))
      (FiniteGrp.of (alternatingGroup (Fin 4)))) 324 ≤ 1617408 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := FiniteGrp.of TernaryThree
  let Q := FiniteGrp.of (alternatingGroup (Fin 4))
  let P : Subgroup Q := alternatingGroup.kleinFour (Fin 4)
  let R : Sylow 3 Q := default
  have hN : Nat.card N = 27 := by
    change Nat.card (Fin 3 → ZMod 3) = 27
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rfl
  have hQ : Nat.card Q = 12 := alternatingGroup.card_of_card_eq_four (by simp)
  have hP : Nat.card P = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 4) hQ (by decide)).1
  let K := Subgroup.closure ((P : Set Q) ∪ (R : Set Q))
  have hPK : P ≤ K := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have hRK : (R : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inr hx)
  have h4 : 4 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le hPK
  have h3 : 3 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le hRK
  have h12 : 12 ∣ Nat.card K := Nat.lcm_dvd h4 h3
  have hgen : K = ⊤ := by
    apply K.eq_top_of_card_eq
    apply Nat.le_antisymm (Nat.card_le_card_of_injective K.subtype K.subtype_injective)
    rw [hQ]
    exact Nat.le_of_dvd Nat.card_pos h12
  let : Finite (MulAut N) := Finite.of_injective
    (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hS := (sylow_action_bounds_order_twenty_seven hN S).1.2
  have hPrank := rank_le_two_of_card_prime_sq Nat.prime_two hP
  have hRrank := rank_le_prime_factor_length R
  rw [hR] at hRrank
  have hPact : Nat.card (P →* S) ≤ 12 ^ 2 :=
    (card_square_one_action_hom_le (fun p : P => kleinFour_sq p)).trans
      ((Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by decide) hPrank))
  have hRact : Nat.card (R →* MulAut N) ≤ 11232 := by
    calc
      _ ≤ Nat.card (MulAut N) ^ Group.rank R := card_monoidHom_le_card_pow_rank
      _ ≤ 11232 ^ 1 := Nat.le_trans (Nat.pow_le_pow_left card_mulAut_ternary_three_le _)
        (Nat.pow_le_pow_right (by decide) (hRrank.trans (by decide +kernel)))
      _ = _ := by decide
  exact (gWith_split_le_of_sylow_restricted_action_hom_count N Q 324 P R hgen
    (IsPGroup.of_card (n := 2) hP) S).trans (Nat.mul_le_mul hPact hRact)

/--
info: 'Erdos1160.gWith_order_three_hundred_twenty_four_elementary_split_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order_three_hundred_twenty_four_elementary_split_le

end Erdos1160
