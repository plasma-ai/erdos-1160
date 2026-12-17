module

public import Erdos1160.Definitions

import Erdos1160.OrderEightSingleActionBound
import Erdos1160.OrderFourHundredFiftyActions
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderSixHundredSylow
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.OrderTwentyFour
import Erdos1160.PrimeSquareAutRankReduction
import Erdos1160.QuinaryGLTwoCubeOne
import Erdos1160.QuinarySylowTwoWreath

/-!
# Groups of order six hundred

A normal subgroup of order five gives an extension over order 120.
A normal subgroup of order twenty-five splits over a complement of
order 24. Count its actions by their two Sylow restrictions.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

private abbrev CyclicKernel := FiniteGrp.of (Multiplicative (ZMod 25))
private abbrev PlaneKernel := FiniteGrp.of (Multiplicative (ZMod 5 × ZMod 5))

private theorem normal_five_order_six_hundred_le :
    gWith (HasNormalPrime 5) 600 ≤ 35640 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := normal_prime_le_of_fixed_quotient_bound 5 120 120 fun Q hQ => by
    let P : Sylow 5 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 24) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 5)) ≤ 24 :=
      (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have he := prime_kernel_extensions_le_of_sylow_restriction 5 24 1 24 Q hQ (by decide) hA
    have hbound : 24 * 5 ^ ((1 : ℕ) + 1).choose 2 = 120 := by decide
    simpa only [hQ, hbound] using he
  exact h.trans (Nat.mul_le_mul_left 120 g_one_hundred_twenty_le_two_hundred_ninety_seven)

private theorem card_hom_of_order_three_le {R D : Type} [Group R] [Finite R] [Group D] [Finite D]
    (hR : Nat.card R = 3) : Nat.card (R →* D) ≤ Nat.card {x : D // x ^ 3 = 1} := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic R := isCyclic_of_prime_card hR
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := R)
  have hzpow : z ^ 3 = 1 := by
    have ho := (orderOf_eq_card_of_forall_mem_zpowers hz).trans hR
    simpa only [ho] using pow_orderOf_eq_one z
  let code (f : R →* D) : {x : D // x ^ 3 = 1} :=
    ⟨f z, by rw [← map_pow, hzpow, map_one]⟩
  refine Nat.card_le_card_of_injective code fun f g h => ?_
  apply MonoidHom.ext
  intro x
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz x)
  rw [map_zpow, map_zpow, show f z = g z from congrArg Subtype.val h]

private theorem order_six_hundred_fixed_split_le
    (N Q : FiniteGrp.{0}) (hQ : Nat.card Q = 24) [Fact (Nat.Prime 2)]
    (S : Sylow 2 (MulAut N)) {b c d : ℕ} (hb : Nat.card S ≤ b)
    (hc : Nat.card {x : S // x ^ 2 = 1} ≤ c) (hd : Nat.card {x : MulAut N // x ^ 3 = 1} ≤ d) :
    gWith (HasSplitPresentation N Q) 600 ≤ max (b ^ 2) (c ^ 3) * d := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 3) hQ (by decide)).1
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 8) hQ (by decide)).1
  have hcomp : P.toSubgroup.IsComplement' R.toSubgroup :=
    Subgroup.isComplement'_of_coprime (by rw [hP, hR, hQ]) (by rw [hP, hR]; decide)
  have hgen : Subgroup.closure ((P : Set Q) ∪ (R : Set Q)) = ⊤ := by
    change Subgroup.closure ((P.toSubgroup : Set Q) ∪ (R.toSubgroup : Set Q)) = ⊤
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    exact hcomp.sup_eq_top
  exact (gWith_split_le_of_sylow_restricted_action_hom_count N Q 600
    P.toSubgroup R.toSubgroup hgen P.isPGroup' S).trans
      (Nat.mul_le_mul (card_hom_from_order_eight_le_of_sq_eq_one hP hb hc)
        ((card_hom_of_order_three_le hR).trans hd))

private theorem order_six_hundred_cyclic_split_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 24) :
    gWith (HasSplitPresentation CyclicKernel Q) 600 ≤ 16 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let D := MulAut CyclicKernel
  let : Finite D := Finite.of_injective (fun f : D => (f : CyclicKernel → CyclicKernel))
    DFunLike.coe_injective
  let : IsCyclic CyclicKernel := inferInstanceAs (IsCyclic (Multiplicative (ZMod 25)))
  have hN : Nat.card CyclicKernel = 25 := Nat.card_zmod 25
  have hD : Nat.card D = 20 := by
    change Nat.card (MulAut CyclicKernel) = 20
    rw [IsCyclic.card_mulAut, hN]
    decide +kernel
  let S : Sylow 2 D := default
  have hS : Nat.card S ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4)
    (card_sylow_two_mulAut_cyclic_prime_square_dvd (p := 5) (by decide) hN S)
  let : IsCyclic D := isCyclic_mulAut_of_cyclic_prime_square (p := 5) (by decide) hN
  let : IsCyclic S := isCyclic_of_injective S.toSubgroup.subtype S.toSubgroup.subtype_injective
  let : Fintype S := Fintype.ofFinite S
  have hSq : Nat.card {x : S // x ^ 2 = 1} ≤ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le (by decide)
  have hcube : Nat.card {x : D // x ^ 3 = 1} ≤ 1 := by
    have hone (x : {x : D // x ^ 3 = 1}) : x.val = 1 := by
      have h₁ := orderOf_dvd_of_pow_eq_one x.property
      have h₂ : orderOf x.val ∣ 20 := hD ▸ orderOf_dvd_natCard x.val
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h₁ h₂))
    exact Finite.card_le_one_iff_subsingleton.mpr
      ⟨fun x y => Subtype.ext ((hone x).trans (hone y).symm)⟩
  exact (order_six_hundred_fixed_split_le CyclicKernel Q hQ S hS hSq hcube).trans (by decide)

private theorem order_six_hundred_plane_split_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 24) :
    gWith (HasSplitPresentation PlaneKernel Q) 600 ≤ 21504 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let D := MulAut PlaneKernel
  let : Finite D := Finite.of_injective (fun f : D => (f : PlaneKernel → PlaneKernel))
    DFunLike.coe_injective
  let c := (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).symm.toAddEquiv.toMultiplicative
  let e : D ≃* GL (Fin 2) (ZMod 5) := (MulAut.congr c).trans (primeCoordinateMulAutEquivGL 5 2)
  let S : Sylow 2 D := default
  let T : Sylow 2 (GL (Fin 2) (ZMod 5)) := S.mapSurjective (f := e.toMonoidHom) e.surjective
  let eST : S ≃* T := S.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective
  have hN : Nat.card PlaneKernel = 25 := by
    change Nat.card (ZMod 5 × ZMod 5) = 25
    rw [Nat.card_prod, Nat.card_zmod]
  have hSq : Nat.card {x : S // x ^ 2 = 1} ≤ 8 :=
    (card_square_eq_one_congr eST).le.trans (card_sylow_two_quinary_plane_sq_eq_one_le T)
  have hcube : Nat.card {x : D // x ^ 3 = 1} ≤ 21 := by
    refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)).le.trans card_cube_one_quinary_gl_two_le
    change x ^ 3 = 1 ↔ e x ^ 3 = 1
    rw [← map_pow, ← map_one (f := e), e.injective.eq_iff]
  exact (order_six_hundred_fixed_split_le PlaneKernel Q hQ S
    (card_sylow_two_mulAut_twenty_five_le hN S) hSq hcube).trans (by decide)

private def SplitOverTwentyFour (N G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 24 ∧ HasSplitPresentation N Q G

private theorem split_over_twenty_four_le (N : FiniteGrp.{0}) (B : ℕ)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = 24 → gWith (HasSplitPresentation N Q) 600 ≤ B) :
    gWith (SplitOverTwentyFour N) 600 ≤ 33 * B := by
  apply (gWith_by_kernel_le (HasSplitPresentation N) 24 600 B ?_ hB).trans
    (Nat.mul_le_mul_right B g_twenty_four_le_thirty_three)
  rintro Q Q' E e ⟨φ, ⟨u⟩⟩
  exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl N) e.symm)⟩⟩

/-- There are at most 745,800 groups of order 600 up to isomorphism. -/
theorem g_six_hundred_le : g 600 ≤ 745800 := by
  let A := classesWith (HasNormalPrime 5) 600
  let B := classesWith (SplitOverTwentyFour CyclicKernel) 600
  let C := classesWith (SplitOverTwentyFour PlaneKernel) 600
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 600} ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_six_hundred_normal_five_or_twenty_five G hG with h | ⟨N, hn, hN⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    let : N.Normal := hn
    have hidx : N.index = 24 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 24 := hQ.symm.index_eq_card.symm.trans hidx
    let u := (SemidirectProduct.mulEquivSubgroup hQ).symm
    rcases mulEquiv_prime_square_models Nat.prime_five hN with h | h
    · obtain ⟨e⟩ := h
      let e' : N ≃* CyclicKernel := e
      let v := u.trans (SemidirectProduct.congr' e' (MulEquiv.refl Q))
      exact Or.inr (Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨v⟩⟩, rfl⟩)
    · obtain ⟨e⟩ := h
      let e' : N ≃* PlaneKernel := e
      let v := u.trans (SemidirectProduct.congr' e' (MulEquiv.refl Q))
      exact Or.inr (Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨v⟩⟩, rfl⟩)
  have hfin : (A ∪ (B ∪ C)).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B ∪ C).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + C.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 745800 := Nat.add_le_add normal_five_order_six_hundred_le
      (Nat.add_le_add (split_over_twenty_four_le CyclicKernel 16 order_six_hundred_cyclic_split_le)
        (split_over_twenty_four_le PlaneKernel 21504 order_six_hundred_plane_split_le))

end Erdos1160

/-- info: 'Erdos1160.g_six_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_six_hundred_le
