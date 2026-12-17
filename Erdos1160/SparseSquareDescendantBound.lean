module

public import Erdos1160.SparseSquareFreeRelationLayer
public import Erdos1160.SparseSquareQuotientDescendants
import all Erdos1160.BinarySquareBasisSupport
import all Erdos1160.FrattiniCoordinates
import all Erdos1160.FrattiniSquareParent
import all Erdos1160.RankClassTwoQuotient
import all Erdos1160.RankWeightedRootAggregation
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.RestrictedKernelCount

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

private theorem exists_sparse_generators (d : ℕ) (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 2 ^ (2 * d)) (hr : Group.rank Q = d)
    (hsquares : Higman.HasCentralElementarySquares Q) (hn : NoSameFrattiniParent Q) :
    ∃ x : Fin d → Q, closure (Set.range x) = ⊤ ∧
      ∀ i j : Fin d, i < j → ∃ a b : ℕ, ⁅x i, x j⁆ = (x i ^ 2) ^ a * (x j ^ 2) ^ b := by
  let hp := IsPGroup.of_card (p := 2) hQ
  have hΦ := (card_frattini_of_two_pow_card hQ).2
  rw [hr, two_mul, Nat.add_sub_cancel_left] at hΦ
  have he : ∀ z : frattini Q, z ^ 2 = 1 :=
    (frattini_eq_square_closure hp) ▸ hsquares.2
  obtain ⟨x, e, hs⟩ := exists_binary_square_coordinates hp d hΦ he
  refine ⟨x, square_basis_generates hp hn x e hs, ?_⟩
  intro i j hij
  let z : frattini Q :=
    ⟨Higman.classTwoSwap (x i) (x j), elementary_swap_mem hp _ _⟩
  let a := (e z).toAdd i
  let b := (e z).toAdd j
  have hz : (e z).toAdd = Pi.single i a + Pi.single j b := by
    funext l
    by_cases hi : l = i
    · subst l
      simp [a, hij.ne]
    by_cases hj : l = j
    · subst l
      simp [b, Ne.symm hij.ne]
    simpa only [Pi.add_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, add_zero] using
      square_basis_support hp hn hr x e hs i j l (Ne.symm hi) (Ne.symm hj)
  let u := binaryFrattiniSquare hp (x i)
  let v := binaryFrattiniSquare hp (x j)
  have hpow (l : Fin d) (c : ZMod 2) :
      e ((binaryFrattiniSquare hp (x l)) ^ c.val) = Multiplicative.ofAdd (Pi.single l c) := by
    rcases Higman.zmod_two_cases c with rfl | rfl
    · simp
    · simpa [show (1 : ZMod 2).val = 1 by decide] using hs l
  have hzu : z = u ^ a.val * v ^ b.val := by
    apply e.injective
    rw [map_mul, show u = binaryFrattiniSquare hp (x i) from rfl,
      show v = binaryFrattiniSquare hp (x j) from rfl, hpow, hpow]
    exact congrArg Multiplicative.ofAdd hz
  refine ⟨a.val, b.val, ?_⟩
  have hval := congrArg (frattini Q).subtype hzu
  simpa only [z, u, v, map_mul, map_pow, coe_subtype, binaryFrattiniSquare,
    Higman.classTwoSwap, commutatorElement_def, mul_inv_rev, mul_assoc] using hval

private theorem sparse_presentation_kernel_le {d : ℕ} (Q : FiniteGrp.{0})
    (hp : IsPGroup 2 Q) (hr : Group.rank Q = d)
    (f : FreeGroup (Fin d) →* Q) (hf : Function.Surjective f) :
    f.ker ≤ exponentTwoLayer ⊤ := by
  let R := exponentTwoLayer (⊤ : Subgroup (FreeGroup (Fin d)))
  let T := exponentTwoLayer (⊤ : Subgroup Q)
  let q := (QuotientGroup.mk' T).comp f
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective T).comp hf
  have hsq (y : Q ⧸ T) : y ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective T y
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (square_mem_exponentTwoLayer (mem_top a))
  have hcomm (a b : Q ⧸ T) : Commute a b := by
    have hinv (z : Q ⧸ T) : z⁻¹ = z :=
      inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hsq z)
    show a * b = b * a
    rw [← hinv (a * b), mul_inv_rev, hinv a, hinv b]
  have hRq : R ≤ q.ker := exponentTwoLayer_top_le_ker q
    (fun a b => hcomm (q a) (q b)) (fun a => hsq (q a))
  have hqindex : q.ker.index = 2 ^ d := by
    rw [index_ker, MonoidHom.range_eq_top.mpr hq, Nat.card_congr Subgroup.topEquiv.toEquiv]
    exact (index_exponentTwoLayer_top_of_isPGroup hp).trans (congrArg (fun n => 2 ^ n) hr)
  have hReq : R = q.ker := eq_of_index_dvd_index hRq (by
    rw [exponentTwoLayer_freeGroup_index d, hqindex])
  change f.ker ≤ R
  rw [hReq]
  intro a ha
  change (QuotientGroup.mk' T) (f a) = 1
  rw [show f a = 1 from ha, map_one]

/-- Bound descendants whose third-layer quotient has a sparse square basis
using the (d^2) bound on its elementary relation layer. -/
theorem sparse_square_descendants_le (d s B : ℕ)
    (hroot : gWith (fun Q => Higman.HasCentralElementarySquares Q ∧
      Group.rank Q = d ∧ NoSameFrattiniParent Q) (2 ^ (2 * d)) ≤ B) :
    gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s ∧
      NoSameFrattiniParent G) (2 ^ (2 * d + s)) ≤ B * 2 ^ (s * (d * d) + d * s.choose 2) := by
  let R (Q : FiniteGrp.{0}) := Higman.HasCentralElementarySquares Q ∧ Group.rank Q = d ∧
    NoSameFrattiniParent Q
  let P (Q G : FiniteGrp.{0}) := ∃ π : G →* Q, Function.Surjective π ∧ π.ker ≤ frattini G
  have hc := gWith_by_restricted_kernel_le R P (2 ^ (2 * d)) (2 ^ (2 * d + s))
      (2 ^ (s * (d * d) + d * s.choose 2)) (by
    rintro Q Q' E e ⟨π, hπ, hker⟩
    exact ⟨e.symm.toMonoidHom.comp π, e.symm.surjective.comp hπ, by
      rwa [MonoidHom.ker_comp_of_injective _ _ e.symm.injective]⟩) (by
    rintro Q hQ ⟨hΦ, hr, hn⟩
    obtain ⟨x, hx, hsparse⟩ := exists_sparse_generators d Q hQ hr hΦ hn
    let hp := IsPGroup.of_card (p := 2) hQ
    let q := FreeGroup.lift x
    have hq : Function.Surjective q := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hx
    have hR := sparse_presentation_kernel_le Q hp hr q hq
    have hi : q.ker.index = 2 ^ (2 * d) :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv).trans hQ
    have hΦeq : exponentTwoLayer (⊤ : Subgroup Q) = closure (Set.range fun z : Q => z ^ 2) :=
      (exponentTwoLayer_top_eq_frattini hp).trans (frattini_eq_square_closure hp)
    have hcenter : exponentTwoLayer (⊤ : Subgroup Q) ≤ center Q := hΦeq ▸ hΦ.1
    have hsquares (z : Q) (hz : z ∈ exponentTwoLayer (⊤ : Subgroup Q)) : z ^ 2 = 1 :=
      congrArg Subtype.val (hΦ.2 ⟨z, hΦeq ▸ hz⟩)
    have hμ := sparse_square_relation_layer_finrank_le x hx hQ hcenter hsquares hsparse
    let _ := finite_exponentTwoNormalKernels q.ker hi s
    apply (fixed_quotient_rank_classes_le_relation_kernels (a := 2 * d) (t := s) Q hQ q hq).trans
    simpa only [Nat.card_fin] using card_exponentTwoNormalKernels_singleStep_le FreeGroup.of
      (FreeGroup.closure_range_of (Fin d)) q.ker hR hi _ hμ s)
  apply le_trans ?_ (hc.trans (Nat.mul_le_mul_right _ hroot))
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨hr, hs, hn⟩
  let hp := IsPGroup.of_card (p := 2) hG
  let U := exponentTwoLayer (⊤ : Subgroup G)
  let T := exponentTwoLayer U
  have ht : Nat.card T = 2 ^ s := hs
  have hquot : Nat.card (G ⧸ T) = 2 ^ (2 * d) := by
    have hi := T.index_mul_card
    rw [index_eq_card, ht, hG, pow_add] at hi
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) hi
  have hle := (exponentTwoLayer_le U).trans (exponentTwoLayer_top_le_frattini hp)
  have hT : T = exponentTwoLayer (frattini G) :=
    congrArg exponentTwoLayer (exponentTwoLayer_top_eq_frattini hp)
  have hnp : NoSameFrattiniParent (G ⧸ T) := by
    intro J hj he
    obtain ⟨H, hi, hm⟩ := exists_frattini_parent_of_third_layer_quotient hp T hT J hj he
    exact hn H hi hm
  exact ⟨FiniteGrp.of (G ⧸ T), hquot, ⟨centralElementarySquares_thirdLayer_quotient G,
    (rank_eq_rank_quotient_of_le_frattini T hle).symm.trans hr, hnp⟩, QuotientGroup.mk' T,
    QuotientGroup.mk'_surjective T, (QuotientGroup.ker_mk' T).le.trans hle⟩

/-- Count all descendants with equal generator rank and square-basis rank
in the third-layer quotient, with the cost expressed only in ranks. -/
theorem sparse_square_descendants_le_uniform (d s : ℕ) :
    gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s ∧
      NoSameFrattiniParent G) (2 ^ (2 * d + s)) ≤
      2 ^ (d * (d - 1) + (s * (d * d) + d * s.choose 2)) := by
  simpa only [← pow_add] using
    sparse_square_descendants_le d s _ (sparse_square_quotient_classes_le_uniform d)

end Erdos1160

/-- info: 'Erdos1160.sparse_square_descendants_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sparse_square_descendants_le

/-- info: 'Erdos1160.sparse_square_descendants_le_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sparse_square_descendants_le_uniform
