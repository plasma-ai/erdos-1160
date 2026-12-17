module

public import Erdos1160.OrderOneHundredEightNormalCount
import Erdos1160.SplitActionCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderFortyEightNormalThree
import all Erdos1160.OrderFortyEightNormalTwo
import all Erdos1160.Order144NormalNine
import all Erdos1160.OrderTwoHundredSixteenNormal
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Order 432 with normal Sylow three

The normal Sylow subgroup of order 27 splits over a complement of order
16. A complement has generator rank at most three or is elementary
abelian. The latter case only uses square-one automorphisms.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

namespace Erdos1160

private abbrev FourBinary := FiniteGrp.of (Multiplicative (Fin 4 → ZMod 2))

private theorem fourBinary_card : Nat.card FourBinary = 16 := by
  change Nat.card (Fin 4 → ZMod 2) = 16
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  rfl

private theorem binary_complement_splits_le (N : FiniteGrp.{0}) [Fact (Nat.Prime 2)]
    (S : Sylow 2 (MulAut N)) (c : ℕ) (hc : Nat.card {s : S // s ^ 2 = 1} ≤ c)
    (hcpos : 0 < c) : gWith (HasSplitPresentation N FourBinary) 432 ≤ c ^ 4 := by
  let : Finite (FourBinary →* S) := Finite.of_injective
    (fun f : FourBinary →* S => (f : FourBinary → S)) DFunLike.coe_injective
  have hQ : IsPGroup 2 FourBinary := IsPGroup.of_card (n := 4) fourBinary_card
  have hsq (x : FourBinary) : x ^ 2 = 1 := by
    rw [pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    change x.toAdd i + x.toAdd i = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide +revert +kernel, zero_mul]
  apply gWith_split_le_of_representatives N FourBinary 432 (c ^ 4)
  refine ⟨FourBinary →* S, inferInstance, (S : Subgroup (MulAut N)).subtype.comp, ?_,
    exists_sylow_action_representatives hQ S⟩
  exact (card_square_one_action_hom_le hsq).trans
    ((Nat.pow_le_pow_left hc _).trans
      (Nat.pow_le_pow_right hcpos (rank_le_of_card_two_pow FourBinary fourBinary_card)))

private def SplitSixteen (N G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 16 ∧ HasSplitPresentation N Q G

private theorem splitSixteen_le (N : FiniteGrp.{0}) [Fact (Nat.Prime 2)]
    (S : Sylow 2 (MulAut N)) (b c : ℕ) (hb : Nat.card S ≤ b)
    (hc : Nat.card {s : S // s ^ 2 = 1} ≤ c) (hbpos : 0 < b) (hcpos : 0 < c) :
    gWith (SplitSixteen N) 432 ≤ 14 * b ^ 3 + c ^ 4 := by
  let A := classesWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 16 ∧
    Group.rank Q ≤ 3 ∧ HasSplitPresentation N Q E) 432
  let B := classesWith (HasSplitPresentation N FourBinary) 432
  have hcover : classesWith (SplitSixteen N) 432 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, Q, hQ, hsplit⟩, rfl⟩
    by_cases hl : Group.rank Q ≤ 3
    · exact Or.inl ⟨G, ⟨hG, Q, hQ, hl, hsplit⟩, rfl⟩
    have hr := rank_le_of_card_two_pow Q (show Nat.card Q = 2 ^ 4 from hQ)
    obtain ⟨e⟩ := (cls_eq_iff Q FourBinary).mp
      (cls_eq_binaryFour_of_rank (IsPGroup.of_card (n := 4) hQ) hQ (by omega))
    obtain ⟨φ, ⟨f⟩⟩ := hsplit
    exact Or.inr ⟨G, ⟨hG, _, ⟨f.trans (SemidirectProduct.congr' (MulEquiv.refl N) e)⟩⟩, rfl⟩
  have hA : A.ncard ≤ 14 * b ^ 3 := by
    apply (gWith_by_kernel_le
      (fun Q E => Group.rank Q ≤ 3 ∧ HasSplitPresentation N Q E) 16 432 (b ^ 3) ?_ ?_).trans
      (Nat.mul_le_mul_right _ g_sixteen_le_fourteen)
    · rintro Q Q' E e ⟨hr, φ, ⟨f⟩⟩
      exact ⟨(Group.rank_congr e).trans_le hr, _,
        ⟨f.trans (SemidirectProduct.congr' (MulEquiv.refl N) e.symm)⟩⟩
    · intro Q hQ
      by_cases hl : Group.rank Q ≤ 3
      · simpa only [hl, true_and] using
          gWith_split_le_of_sylow_aut N Q 432 b 3 (IsPGroup.of_card (n := 4) hQ) hl S hb hbpos
      · simp [gWith, hl]
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hA (binary_complement_splits_le N S c hc hcpos)

/-- At most 714048 classes of groups of order 432 have a normal Sylow subgroup
of order 27. -/
theorem g_four_hundred_thirty_two_normal_sylow_three_le :
    gWith HasNormalOrderTwentySeven 432 ≤ 714048 := by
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
  let Y (x : X) := classesWith (SplitSixteen (P x)) 432
  let Z := classesWith HasNormalOrderTwentySeven 432
  let (x : X) : Finite (Y x) := classesWith_finite _ _
  have hcover (z : Z) : ∃ x : X, z.val ∈ Y x := by
    obtain ⟨G, ⟨hG, N, hn, hN⟩, hz⟩ := z.property
    let : N.Normal := hn
    have hindex : N.index = 16 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime
      (show Nat.Coprime (Nat.card N) N.index by rw [hN, hindex]; decide)
    have hQc : Nat.card Q = 16 := hQ.symm.index_eq_card.symm.trans hindex
    let x : X := ⟨cls (FiniteGrp.of N), FiniteGrp.of N, hN, rfl⟩
    obtain ⟨e⟩ := (cls_eq_iff (FiniteGrp.of N) (P x)).mp (hcls x).symm
    let v := (SemidirectProduct.mulEquivSubgroup hQ).symm.trans
      (SemidirectProduct.congr' e (MulEquiv.refl Q))
    exact ⟨x, G, ⟨hG, FiniteGrp.of Q, hQc, _, ⟨v⟩⟩, hz⟩
  let encode (z : Z) : Σ x : X, Y x := ⟨(hcover z).choose, z.val, (hcover z).choose_spec⟩
  have hencode : Function.Injective encode := by
    intro w z h
    exact Subtype.ext (congrArg (fun s : Σ x : X, Y x => s.2.val) h)
  have hsize (x : X) : Nat.card (Y x) ≤ 58640 + if x = y then 420848 else 0 := by
    let S : Sylow 2 (MulAut (P x)) := default
    have h := sylow_action_bounds_order_twenty_seven (hp x) S
    change gWith (SplitSixteen (P x)) 432 ≤ _
    by_cases hx : x = y
    · rw [ite_eq_left hx]
      exact splitSixteen_le (P x) S 32 12 h.1.1 h.1.2 (by decide) (by decide)
    · rw [ite_eq_right hx, add_zero]
      have hs := h.2 (fun he => hx ((hy x).mp he))
      exact splitSixteen_le (P x) S 16 6 hs.1 hs.2 (by decide) (by decide)
  have hcard : Fintype.card X = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact g_twenty_seven
  calc
    _ = Nat.card Z := rfl
    _ ≤ Nat.card (Σ x : X, Y x) := Nat.card_le_card_of_injective encode hencode
    _ = ∑ x : X, Nat.card (Y x) := Nat.card_sigma
    _ ≤ ∑ x : X, (58640 + if x = y then 420848 else 0) :=
      Finset.sum_le_sum fun x _ => hsize x
    _ = 714048 := by simp [Finset.sum_add_distrib, hcard]

end Erdos1160

/--
info: 'Erdos1160.g_four_hundred_thirty_two_normal_sylow_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_thirty_two_normal_sylow_three_le
