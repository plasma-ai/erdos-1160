module

public import Erdos1160.OrderThreeHundredTwentyFour
public import Erdos1160.TernaryThreeCubeOneCount
public import Erdos1160.OrderThreeHundredTwentyFourKlein
public import Erdos1160.OrderThreeHundredTwentyFourSylow

import all Erdos1160.OrderThreeHundredSharp
import all Erdos1160.OrderThreeHundredTwentyFourActions
import all Erdos1160.FrattiniCoprimeSylow
import Erdos1160.OrderEightyOneCount
import Erdos1160.KleinOddActionBound
import Erdos1160.OrderEightyOne
import Erdos1160.SylowCore

/-!
# Groups of order 324

The Sylow three subgroup is normal, or the alternating quotient gives
a normal Klein four subgroup or an elementary abelian kernel with an
alternating complement. Sum the three corresponding action bounds.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem gWith_order324_normal_klein_le_1215 :
    gWith (fun G => ∃ P : FiniteGrp.{0}, Nat.card P = 81 ∧
      HasSplitPresentation (FiniteGrp.of Klein) P G) 324 ≤ 1215 := by
  let N := FiniteGrp.of Klein
  refine (gWith_by_kernel_le
    (P := fun P G => HasSplitPresentation N P G) 81 324 81 ?_ ?_).trans
      (Nat.mul_le_mul_right _ g_eighty_one_le_15)
  · rintro P P' G e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e.symm)⟩⟩
  · intro P hP
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let : Finite (P →* MulAut N) := Finite.of_injective
      (fun φ : P →* MulAut N => (φ : P → MulAut N)) DFunLike.coe_injective
    apply gWith_split_le_of_representatives N P 324 81
    have hOdd : Odd (Nat.card P) := by rw [hP]; decide
    exact ⟨P →* MulAut N, inferInstance, id,
      (card_klein_four_actions_of_odd_card_le hOdd).trans_eq hP,
      fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩

/-- The normal Sylow three family at order 324 has at most 81120 classes. -/
theorem gWith_order324_normal_three_le_81120 :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) 324 ≤ 81120 := by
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
    (hR.trans (Nat.mul_le_mul_right _ g_eighty_one_le_15))

/-- An elementary ternary kernel with alternating quotient contributes at most
104976 split classes at order 324. -/
theorem gWith_order324_elementary_split_le_104976 :
    gWith (HasSplitPresentation (FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3)))
      (FiniteGrp.of (alternatingGroup (Fin 4)))) 324 ≤ 104976 := by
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
  have hPact : Nat.card (P →* S) ≤ 12 ^ 2 :=
    (card_square_one_action_hom_le (fun p : P => kleinFour_sq p)).trans
      ((Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by decide) hPrank))
  have hRact : Nat.card (R →* MulAut N) ≤ 729 := by
    apply (card_order_three_hom_le_cube_one hR).trans
    let e := (Matrix.GeneralLinearGroup.toLin (n := Fin 3) (R := ZMod 3)).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) (Fin 3 → ZMod 3))
    let f := e.symm.toMonoidHom.comp (primeMulAutToLinearEquiv 3 3)
    let encode (x : {a : MulAut N // a ^ 3 = 1}) :
        {A : Matrix (Fin 3) (Fin 3) (ZMod 3) // A ^ 3 = 1} :=
      ⟨(f x.val).val, by
        let a : MulAut (Multiplicative (Fin 3 → ZMod 3)) := x.val
        have h : f a ^ 3 = 1 :=
          (map_pow f a 3).symm.trans ((congrArg f (show a ^ 3 = 1 from x.property)).trans (map_one f))
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h⟩
    have hf : Function.Injective encode := by
      intro x y h
      apply Subtype.ext
      exact (e.symm.injective.comp (primeMulAutToLinearEquiv_injective 3 3))
        (Units.ext (congrArg Subtype.val h))
    exact (Nat.card_le_card_of_injective encode hf).trans card_ternary_three_cube_one_matrices_le
  exact (gWith_split_le_of_sylow_restricted_action_hom_count N Q 324 P R hgen
    (IsPGroup.of_card (n := 2) hP) S).trans (Nat.mul_le_mul hPact hRact)

/-- There are at most 187311 isomorphism classes of groups of order 324. -/
theorem g_three_hundred_twenty_four_le_187311 : g 324 ≤ 187311 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) 324
  let B := classesWith (fun G => ∃ P : FiniteGrp.{0}, Nat.card P = 81 ∧
    HasSplitPresentation (FiniteGrp.of Klein) P G) 324
  let C := classesWith (HasSplitPresentation (FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3)))
    (FiniteGrp.of (alternatingGroup (Fin 4)))) 324
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 324} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    let P : Sylow 3 G := default
    have hP : Nat.card P = 81 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 4) hG (by decide)).1
    by_cases hPn : (P : Subgroup G).Normal
    · exact Or.inl (Or.inl ⟨G, ⟨hG, P, hPn, hP⟩, rfl⟩)
    obtain ⟨f, hf, hK⟩ := order_three_hundred_twenty_four_of_nonnormal_three hG P hPn
    rcases order_three_hundred_twenty_four_klein_or_elementary_split hG f hf hK with h | h
    · obtain ⟨N, hNn, hN, ⟨eN⟩⟩ := h
      let : N.Normal := hNn
      have hcomp : N.IsComplement' (P : Subgroup G) :=
        Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; decide)
      let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' eN (MulEquiv.refl P))
      exact Or.inl (Or.inr ⟨G, ⟨hG, FiniteGrp.of P, hP, _, ⟨e⟩⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard + C.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 187311 := Nat.add_le_add
      (Nat.add_le_add gWith_order324_normal_three_le_81120
        gWith_order324_normal_klein_le_1215)
      gWith_order324_elementary_split_le_104976

/-- info: 'Erdos1160.g_three_hundred_twenty_four_le_187311' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_twenty_four_le_187311

end Erdos1160
