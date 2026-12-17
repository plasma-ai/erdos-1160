module

public import Erdos1160.OrderOneHundredNinetyTwoSymmetricFour
public import Erdos1160.TwoThreeFourFixedKernelCount

import all Erdos1160.ElementaryEightPairActions
import all Erdos1160.OrderEightAutomorphismCount
import all Erdos1160.OrderNinetySixSymmetricFour
import all Erdos1160.OrderOneHundredNinetyTwoSymmetricFour
import all Erdos1160.SymmetricFourCentralExtension
import Mathlib.Algebra.Module.ZMod

/-!
# Fixed relator counts for symmetric quotients at order 192
-/

@[expose] public section

open CategoryTheory Equiv Finset

namespace Erdos1160

private theorem card_subtype_eq_filter {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    Nat.card {x : X // P x} = (univ.filter P).card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (by simp)

private theorem cube_action_eq_one {N : Type} [Group N] [Finite N]
    (hAut : ¬ 3 ∣ Nat.card (MulAut N)) (α : MulAut N) (hα : α ^ 3 = 1) : α = 1 := by
  by_contra hne
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have ho : orderOf α = 3 := orderOf_eq_prime hα hne
  exact hAut (ho ▸ orderOf_dvd_natCard α)

private theorem count_with_fixed_actions {N I : Type} [Group N] [Finite N] [Fintype I]
    (hN : Nat.card N = 8) (hcomm : ∀ x y : N, Commute x y)
    (action : I → Bool → MulAut N)
    (hcover : ∀ d : TwoThreeFourLiftData N, d.Admissible →
      ∃ i, ∃ e : MulAut N, ∀ t n, e (d.action t n) = action i t (e n))
    {B : ℕ}
    (hcount : (∑ i : I, Nat.card {x : N // action i false x = x} *
      Nat.card {x : N // (action i false * action i true) x = x}) ≤ B) :
    gWith (fun G => Nonempty (GroupExtension N G (Perm (Fin 4)))) 192 ≤ B :=
  gWith_two_three_four_kernel_eight_le_of_fixed_fibers hN hcomm
    twoPermutation_sq threePermutation_cube two_mul_threePermutation_fourth
    symmetric_four_two_three_generates action hcover hcount

private abbrev CyclicScale := {u : ZMod 8 // u ^ 2 = 1}

private def cyclicScaleAut (u : CyclicScale) : MulAut CyclicEight192 :=
  let e : ZMod 8 ≃+ ZMod 8 :=
    { toFun := fun x => u.val * x
      invFun := fun x => u.val * x
      left_inv := fun x => by
        change u.val * (u.val * x) = x
        rw [← mul_assoc, ← pow_two, u.property, one_mul]
      right_inv := fun x => by
        change u.val * (u.val * x) = x
        rw [← mul_assoc, ← pow_two, u.property, one_mul]
      map_add' := fun x y => mul_add _ _ _ }
  e.toMultiplicative

private theorem cyclic_scale_covers (α : MulAut CyclicEight192) (ha : α ^ 2 = 1) :
    ∃ u : CyclicScale, cyclicScaleAut u = α := by
  let f : ZMod 8 ≃+ ZMod 8 := AddEquiv.toMultiplicative.symm α
  let v := f 1
  have hscalar (x : ZMod 8) : f x = v * x := by
    have h := ZMod.map_smul f x (1 : ZMod 8)
    change f (x * 1) = x * v at h
    rw [mul_one] at h
    exact h.trans (mul_comm _ _)
  have hv : v ^ 2 = 1 := by
    rw [pow_two, ← hscalar v]
    rw [pow_two] at ha
    have h := DFunLike.congr_fun ha (Multiplicative.ofAdd (1 : ZMod 8))
    change α (α (Multiplicative.ofAdd (1 : ZMod 8))) = Multiplicative.ofAdd (1 : ZMod 8) at h
    exact congrArg Multiplicative.toAdd h
  refine ⟨⟨v, hv⟩, ?_⟩
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  change v * x.toAdd = f x.toAdd
  exact (hscalar _).symm

private def cyclicFiber (u : CyclicScale) : ℕ :=
  (univ.filter fun x : ZMod 8 => u.val * x = x).card

private theorem cyclic_fixed_card (u : CyclicScale) :
    Nat.card {x : CyclicEight192 // cyclicScaleAut u x = x} = cyclicFiber u := by
  refine (Nat.card_congr (Multiplicative.toAdd.subtypeEquiv ?_)).trans
    (card_subtype_eq_filter (fun x : ZMod 8 => u.val * x = x))
  intro x
  exact Multiplicative.toAdd.injective.eq_iff.symm

private theorem cyclic_eight_fixed_count :
    gWith (fun G => Nonempty (GroupExtension CyclicEight192 G SymmetricFour192)) 192 ≤ 88 := by
  let action (i : CyclicScale) (t : Bool) := if t then 1 else cyclicScaleAut i
  have hs : (∑ i : CyclicScale, cyclicFiber i * cyclicFiber i) = 88 := by
    decide +kernel
  have hN : Nat.card CyclicEight192 = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine count_with_fixed_actions hN (fun x y => mul_comm x y) action ?_ ?_
  · intro d hd
    have hb := cube_action_eq_one three_not_dvd_card_mulAut_cyclic_eight (d.action true) hd.action_cube
    obtain ⟨i, hi⟩ := cyclic_scale_covers (d.action false) hd.action_sq
    refine ⟨i, 1, ?_⟩
    intro t x
    cases t <;> simp [action, hi, hb]
  · simpa only [action, Bool.false_eq_true, ite_false, ite_true, mul_one, cyclic_fixed_card] using hs.le

private abbrev FixedFourTwo := Multiplicative (ZMod 4 × ZMod 2)

local instance fixedFourTwoFintype : Fintype (Multiplicative (ZMod 4 × ZMod 2)) :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 2))

local instance fixedFourTwoDecidableEq : DecidableEq (Multiplicative (ZMod 4 × ZMod 2)) :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private theorem four_two_map_spec (p : GeneratorPairs FixedFourTwo) :
    Function.Bijective (fourTwoMap p) ∧
      (∀ x y, fourTwoMap p (x * y) = fourTwoMap p x * fourTwoMap p y) ∧
      fourTwoMap p fourTwoRot = p.val.1 ∧ fourTwoMap p fourTwoOther = p.val.2 := by
  revert p
  decide +kernel

private noncomputable def fourTwoAut (p : GeneratorPairs FixedFourTwo) : MulAut FixedFourTwo :=
  { Equiv.ofBijective (fourTwoMap p) (four_two_map_spec p).1 with
    map_mul' := (four_two_map_spec p).2.1 }

private abbrev FourTwoInvolutions :=
  {p : GeneratorPairs FixedFourTwo // ∀ x : FixedFourTwo, fourTwoMap p (fourTwoMap p x) = x}

private theorem four_two_involutions_cover (α : MulAut FixedFourTwo) (ha : α ^ 2 = 1) :
    ∃ p : FourTwoInvolutions, fourTwoAut p.val = α := by
  have hgen : ∀ x : FixedFourTwo, ∃ i : Fin 4,
      x = fourTwoRot ^ i.val ∨ x = fourTwoOther * fourTwoRot ^ i.val := by
    decide +kernel
  obtain ⟨h₁, h₂, h₃, h₄⟩ : fourTwoRot ^ 2 ≠ 1 ∧ fourTwoOther ^ 2 = 1 ∧
      fourTwoOther ≠ 1 ∧ fourTwoOther ≠ fourTwoRot ^ 2 := by
    decide +kernel
  let p : GeneratorPairs FixedFourTwo :=
    ⟨(α fourTwoRot, α fourTwoOther),
      fun h => h₁ (α.injective ((map_pow α fourTwoRot 2).trans (h.trans α.map_one.symm))),
      (map_pow α fourTwoOther 2).symm.trans ((congrArg α h₂).trans α.map_one),
      fun h => h₃ (α.injective (h.trans α.map_one.symm)),
      fun h => h₄ (α.injective (h.trans (map_pow α fourTwoRot 2).symm))⟩
  have hmap : fourTwoAut p = α := by
    have hrot : fourTwoAut p fourTwoRot = α fourTwoRot := (four_two_map_spec p).2.2.1
    have hother : fourTwoAut p fourTwoOther = α fourTwoOther := (four_two_map_spec p).2.2.2
    apply MulEquiv.ext
    intro x
    obtain ⟨i, hi | hi⟩ := hgen x <;> rw [hi] <;> simp only [map_mul, map_pow, hrot, hother]
  have hp (x : FixedFourTwo) : fourTwoMap p (fourTwoMap p x) = x := by
    change fourTwoAut p (fourTwoAut p x) = x
    rw [hmap]
    rw [pow_two] at ha
    exact DFunLike.congr_fun ha x
  exact ⟨⟨p, hp⟩, hmap⟩

private def fourTwoFiber (u : FourTwoInvolutions) : ℕ :=
  (univ.filter fun x : FixedFourTwo => fourTwoMap u.val x = x).card

private theorem four_two_fixed_card (p : FourTwoInvolutions) :
    Nat.card {x : FixedFourTwo // fourTwoAut p.val x = x} = fourTwoFiber p :=
  card_subtype_eq_filter (fun x : FixedFourTwo => fourTwoMap p.val x = x)

private theorem four_times_two_fixed_count :
    gWith (fun G => Nonempty (GroupExtension CyclicFourTimesTwo192 G SymmetricFour192)) 192 ≤ 144 := by
  let action (i : FourTwoInvolutions) (t : Bool) := if t then 1 else fourTwoAut i.val
  have hs : (∑ i : FourTwoInvolutions, fourTwoFiber i * fourTwoFiber i) = 144 := by
    decide +kernel
  have hN : Nat.card CyclicFourTimesTwo192 = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  refine count_with_fixed_actions hN (fun x y => mul_comm x y) action ?_ ?_
  · intro d hd
    have hb := cube_action_eq_one three_not_dvd_card_mulAut_cyclic_four_times_two (d.action true)
      hd.action_cube
    obtain ⟨i, hi⟩ := four_two_involutions_cover (d.action false) hd.action_sq
    refine ⟨i, 1, ?_⟩
    intro t x
    cases t <;> simp [action, hi, hb]
  · simpa only [action, Bool.false_eq_true, ite_false, ite_true, mul_one, four_two_fixed_card] using hs.le

private def elementaryActionColumns : PairIndex → Bool → Cols
  | Sum.inl b, false => if b then involutionColumns else identityColumns
  | Sum.inl _, true => identityColumns
  | Sum.inr i, false => rotatedAlpha i
  | Sum.inr _, true => rotationColumns

private theorem columns_pair_rep (i : PairIndex) (t : Bool) :
    columns (pairRep i t) = elementaryActionColumns i t := by
  cases i with
  | inl b =>
    cases b <;> cases t <;>
      simp [pairRep, elementaryActionColumns, firstInvolution, columns_columnsAut, columns_one]
  | inr i =>
    cases t <;>
      simp [pairRep, elementaryActionColumns, rotatedAlphaAut, fixedRotation, columns_columnsAut]

private def columnFixed (c : Cols) : ℕ :=
  (univ.filter fun x : Vec => applyColumns c x = x).card

private theorem card_fixed_columns (a : MulAut CoordGroup) :
    Nat.card {x : CoordGroup // a x = x} = columnFixed (columns a) := by
  refine (Nat.card_congr (Multiplicative.toAdd.subtypeEquiv ?_)).trans
    (card_subtype_eq_filter (fun x : Vec => applyColumns (columns a) x = x))
  intro x
  rw [apply_columns]
  exact Multiplicative.toAdd.injective.eq_iff.symm

private theorem elementary_eight_fixed_count :
    gWith (fun G => Nonempty (GroupExtension CoordGroup G SymmetricFour192)) 192 ≤ 112 := by
  have hN : Nat.card CoordGroup = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  have hs : (∑ i : PairIndex, columnFixed (elementaryActionColumns i false) *
    columnFixed (columnProduct (elementaryActionColumns i false) (elementaryActionColumns i true))) = 112 := by
    decide +kernel
  refine count_with_fixed_actions hN (fun x y => mul_comm x y) pairRep ?_ ?_
  · intro d h
    obtain ⟨i, e, ha, hb⟩ := pair_cover (d.action false) (d.action true)
      h.action_sq h.action_cube h.action_fourth
    refine ⟨i, e, fun t x => ?_⟩
    cases t
    · exact action_intertwines_of_conj ha x
    · exact action_intertwines_of_conj hb x
  · simpa only [card_fixed_columns, columns_mul, columns_pair_rep] using hs.le

/-- Counting the fixed relator values in the three abelian kernels gives
at most 664 classes with a symmetric quotient and an order-eight kernel. -/
theorem gWith_symmetric_four_kernel_eight_le_664 :
    gWith (ExtensionOfKernelOrder 8 (Perm (Fin 4))) 192 ≤ 664 := by
  let A := classesWith (fun G => Nonempty (GroupExtension CyclicEight192 G SymmetricFour192)) 192
  let B := classesWith (fun G => Nonempty (GroupExtension CyclicFourTimesTwo192 G SymmetricFour192)) 192
  let C := classesWith (fun G => Nonempty (GroupExtension CoordGroup G SymmetricFour192)) 192
  let D := classesWith (fun G => Nonempty (GroupExtension (DihedralGroup 4) G SymmetricFour192)) 192
  let E := classesWith (fun G => Nonempty (GroupExtension (QuaternionGroup 2) G SymmetricFour192)) 192
  have hsub : classesWith (ExtensionOfKernelOrder 8 SymmetricFour192) 192 ⊆
      A ∪ (B ∪ (C ∪ (D ∪ E))) := by
    rintro _ ⟨G, ⟨hG, N, hN, ⟨S⟩⟩, rfl⟩
    rcases order_eight_models N hN with e | e | e | e | e <;> obtain ⟨e⟩ := e
    · exact Or.inl ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, ⟨changeKernel (e.trans tupleCoordinates.toMultiplicative).symm S⟩⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩)))
  have hD8 : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hQ8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hA : A.ncard ≤ 88 := cyclic_eight_fixed_count
  have hB : B.ncard ≤ 144 := four_times_two_fixed_count
  have hC : C.ncard ≤ 112 := elementary_eight_fixed_count
  have hD : D.ncard ≤ 32 :=
    (gWith_symmetric_four_kernel_no_cubic_action_le hD8 three_not_dvd_card_mulAut_dihedral_four).trans
      (Nat.mul_le_mul card_mulAut_dihedral_four_le (Nat.pow_le_pow_left card_center_dihedral_four_le 2))
  have hE : E.ncard ≤ 288 :=
    (gWith_symmetric_four_kernel_cubic_action_le hQ8).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ card_mulAut_quaternion_two_le)
        (Nat.pow_le_pow_left card_center_quaternion_two_le 2))
  have hfin : (A ∪ (B ∪ (C ∪ (D ∪ E)))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))))
  have hle := Set.ncard_le_ncard hsub hfin
  have hAB := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ E)))
  have hBC := Set.ncard_union_le B (C ∪ (D ∪ E))
  have hCD := Set.ncard_union_le C (D ∪ E)
  have hDE := Set.ncard_union_le D E
  change (classesWith (ExtensionOfKernelOrder 8 SymmetricFour192) 192).ncard ≤ 664
  omega

end Erdos1160

/-- info: 'Erdos1160.gWith_symmetric_four_kernel_eight_le_664' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_symmetric_four_kernel_eight_le_664
