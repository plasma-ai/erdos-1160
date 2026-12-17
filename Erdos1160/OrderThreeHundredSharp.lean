module

public import Erdos1160.OrderThreeHundred

import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.OrderFourHundredFiftyActions
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderThreeHundredCentral
import Erdos1160.OrderTwelve
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SylowCore
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Groups of order 300

A normal Sylow subgroup of order 25 gives a split extension. The
cyclic and elementary abelian kernels have different automorphism
orders. The nonnormal Sylow family is the cyclic-by-alternating
direct product.
-/

@[expose] public section

open CategoryTheory
open scoped MatrixGroups

namespace Erdos1160

private abbrev Plane := FiniteGrp.of (Multiplicative (ZMod 5 × ZMod 5))
private abbrev GL₂ := GL (Fin 2) (ZMod 5)

private noncomputable def planeAutEquivGL : MulAut Plane ≃* GL₂ := by
  let V := Fin 2 → ZMod 5
  let W := ZMod 5 × ZMod 5
  let eV : Multiplicative W ≃* Multiplicative V :=
    (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).symm.toAddEquiv.toMultiplicative
  let eL : MulAut (Multiplicative V) ≃* (V ≃ₗ[ZMod 5] V) :=
    { toFun := fun f =>
        let a := AddEquiv.toMultiplicative.symm f
        { a with map_smul' := (a.toAddMonoidHom.toZModLinearMap 5).map_smul }
      invFun := fun f => f.toAddEquiv.toMultiplicative
      left_inv := fun f => MulEquiv.ext fun _ => rfl
      right_inv := fun f => LinearEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => LinearEquiv.ext fun _ => rfl }
  let eM : GL₂ ≃* (V ≃ₗ[ZMod 5] V) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  exact (MulAut.congr eV).trans (eL.trans eM.symm)

private abbrev QuinaryMatrix := Matrix (Fin 2) (Fin 2) (ZMod 5)

set_option maxRecDepth 6000 in
private theorem card_cube_one_quinary_matrix :
    Nat.card {A : QuinaryMatrix // A ^ 3 = 1} = 21 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem card_cube_one_quinary_plane : Nat.card {a : MulAut Plane // a ^ 3 = 1} ≤ 21 := by
  let f (a : {a : MulAut Plane // a ^ 3 = 1}) : {A : QuinaryMatrix // A ^ 3 = 1} :=
    ⟨(planeAutEquivGL a).val, by
      have h : (planeAutEquivGL a) ^ 3 = 1 := by rw [← map_pow, a.property, map_one]
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (planeAutEquivGL.injective (Units.ext (congrArg Subtype.val h)))
  exact (Nat.card_le_card_of_injective f hf).trans_eq card_cube_one_quinary_matrix

private theorem card_order_three_hom_le_cube_one {R A : Type*} [Group R] [Finite R] [Group A] [Finite A]
    (hR : Nat.card R = 3) : Nat.card (R →* A) ≤ Nat.card {a : A // a ^ 3 = 1} := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 (hR ▸ dvd_rfl)
  have hgen : Subgroup.closure {z} = ⊤ := by
    rw [← Subgroup.zpowers_eq_closure]
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hz, hR]
  have hzpow : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  let eval (f : R →* A) : {a : A // a ^ 3 = 1} :=
    ⟨f z, by rw [← map_pow, hzpow, map_one]⟩
  apply Nat.card_le_card_of_injective eval
  intro f g h
  apply MonoidHom.eq_of_eqOn_dense hgen
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact congrArg Subtype.val h

private theorem gWith_order_three_hundred_fixed_split_le
    (N Q : FiniteGrp.{0}) (hN : Nat.card N = 25) (hQ : Nat.card Q = 12) :
    gWith (HasSplitPresentation N Q) 300 ≤ 32 ^ 2 * Nat.card {a : MulAut N // a ^ 3 = 1} := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 3) hQ (by decide)).1
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 4) hQ (by decide)).1
  let K := Subgroup.closure ((P : Set Q) ∪ (R : Set Q))
  have hPK : (P : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have hRK : (R : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inr hx)
  have h4 : 4 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le hPK
  have h3 : 3 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le hRK
  have h12 : 12 ∣ Nat.card K := Nat.lcm_dvd h4 h3
  have hgen : K = ⊤ := by
    apply K.eq_top_of_card_eq
    apply Nat.le_antisymm (Subgroup.card_le_of_le (show K ≤ ⊤ from le_top) |>.trans_eq Subgroup.card_top)
    rw [hQ]
    exact Nat.le_of_dvd Nat.card_pos h12
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hS := card_sylow_two_mulAut_twenty_five_le hN S
  have hPrank := rank_le_two_of_card_prime_sq Nat.prime_two hP
  calc
    _ ≤ Nat.card (P →* S) * Nat.card (R →* MulAut N) :=
      gWith_split_le_of_sylow_restricted_action_hom_count N Q 300 P R hgen P.isPGroup' S
    _ ≤ 32 ^ 2 * Nat.card {a : MulAut N // a ^ 3 = 1} := Nat.mul_le_mul
      (card_monoidHom_le_card_pow_rank.trans
        ((Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by decide) hPrank)))
      (card_order_three_hom_le_cube_one hR)

private def OrderThreeHundredKernelFamily (N G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 12 ∧ HasSplitPresentation N Q G

private theorem gWith_order_three_hundred_kernel_family_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 25) :
    gWith (OrderThreeHundredKernelFamily N) 300 ≤ g 12 * (32 ^ 2 * Nat.card {a : MulAut N // a ^ 3 = 1}) := by
  apply gWith_by_kernel_le
  · rintro Q Q' E e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e.symm)⟩⟩
  · intro Q hQ
    exact gWith_order_three_hundred_fixed_split_le N Q hN hQ

/-- There are at most 157697 isomorphism classes of groups of order 300. -/
theorem g_three_hundred_le_of_cube_one_actions : g 300 ≤ 157697 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let K₁ := FiniteGrp.of (Multiplicative (ZMod 25))
  let K₂ := FiniteGrp.of (Multiplicative (ZMod 5 × ZMod 5))
  let D := FiniteGrp.of (CyclicPrime 5 × alternatingGroup (Fin 5))
  let A := classesWith (OrderThreeHundredKernelFamily K₁) 300
  let B := classesWith (OrderThreeHundredKernelFamily K₂) 300
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 300} ⊆ (A ∪ B) ∪ {cls D} := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_three_hundred_sylow_five_cases hG with ⟨P, hPn, hP⟩ | ⟨K, _, hK, ⟨e⟩⟩
    · let : P.Normal := hPn
      have hidx : P.index = 12 := by
        have h := P.card_mul_index
        rw [hP, hG] at h
        omega
      have hcop : (Nat.card P).Coprime P.index := by rw [hP, hidx]; decide
      obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
      have hQcard := hQ.symm.index_eq_card.symm.trans hidx
      let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
      rcases order_prime_square_models Nat.prime_five (FiniteGrp.of P) hP with h | h
      · obtain ⟨u⟩ := h
        let v := e.trans (SemidirectProduct.congr' u (MulEquiv.refl Q))
        exact Or.inl (Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨v⟩⟩, rfl⟩)
      · obtain ⟨u⟩ := h
        let v := e.trans (SemidirectProduct.congr' u (MulEquiv.refl Q))
        exact Or.inl (Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨v⟩⟩, rfl⟩)
    · exact Or.inr ((cls_eq_iff G D).mpr
        (order_three_hundred_mulEquiv_cyclic_five_prod_alternating_five hG K hK e))
  have hK₁ : Nat.card K₁ = 25 := by change Nat.card (CyclicPrime 25) = 25; simp [CyclicPrime]
  have hK₂ : Nat.card K₂ = 25 := by
    change Nat.card (ZMod 5 × ZMod 5) = 25
    rw [Nat.card_prod, Nat.card_zmod]
  have hAut₁ : Nat.card (MulAut K₁) = 20 := by
    let : IsCyclic K₁ := inferInstanceAs (IsCyclic (CyclicPrime 25))
    rw [IsCyclic.card_mulAut, hK₁]
    decide +kernel
  have hCyclic : Nat.card {a : MulAut K₁ // a ^ 3 = 1} ≤ 1 := by
    let : Subsingleton {a : MulAut K₁ // a ^ 3 = 1} := ⟨fun a b => by
      have h (x : {a : MulAut K₁ // a ^ 3 = 1}) : (x : MulAut K₁) = 1 := by
        apply orderOf_eq_one_iff.mp
        exact Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 20)
          (orderOf_dvd_of_pow_eq_one x.property) (hAut₁ ▸ orderOf_dvd_natCard x.val)
      exact Subtype.ext ((h a).trans (h b).symm)⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  have hElementary : Nat.card {a : MulAut K₂ // a ^ 3 = 1} ≤ 21 := card_cube_one_quinary_plane
  have hA := gWith_order_three_hundred_kernel_family_le K₁ hK₁
  have hB := gWith_order_three_hundred_kernel_family_le K₂ hK₂
  have ha : A.ncard ≤ 7 * (32 ^ 2 * 1) :=
    hA.trans (Nat.mul_le_mul g_twelve_le_seven (Nat.mul_le_mul_left _ hCyclic))
  have hb : B.ncard ≤ 7 * (32 ^ 2 * 21) :=
    hB.trans (Nat.mul_le_mul g_twelve_le_seven (Nat.mul_le_mul_left _ hElementary))
  calc
    g 300 ≤ ((A ∪ B) ∪ {cls D}).ncard := Set.ncard_le_ncard hsub
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union (Set.finite_singleton _))
    _ ≤ A.ncard + B.ncard + 1 := (Set.ncard_union_le _ _).trans
      (by simpa only [Set.ncard_singleton] using Nat.add_le_add_right (Set.ncard_union_le A B) 1)
    _ ≤ 157697 := Nat.add_le_add_right (Nat.add_le_add ha hb) 1

/--
info: 'Erdos1160.g_three_hundred_le_of_cube_one_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_le_of_cube_one_actions

end Erdos1160
