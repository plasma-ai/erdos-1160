module

public import Erdos1160.AbelianExtensionSylowCount

import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.OrderEightSingleActionBound
import Erdos1160.OrderTwentyFour
import Erdos1160.PrimeMatrixActionCount
import Erdos1160.TernaryGLThreeCubeOne
import Erdos1160.TernarySylowTwoWreath

/-!
# Extensions of order 648 with an elementary abelian kernel of order 27

The quotient has order 24. Normalize the action of its Sylow two
subgroup and count the image of a generator of its Sylow three subgroup.
Restriction to the latter subgroup gives the extension relator count.
-/

@[expose] public section

open scoped MatrixGroups
open MulAction

namespace Erdos1160

private abbrev Kernel := Multiplicative (Fin 3 → ZMod 3)

private theorem card_kernel : Nat.card Kernel = 27 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem normalized_action_cover {D Q : Type} [Group D] [Finite D] [Group Q] [Finite Q]
    [Fact (Nat.Prime 2)] (P : Sylow 2 Q) (S : Sylow 2 D) (a : Q →* D) :
    ∃ e : D, ∀ x : P, MulAut.conj e (a x) ∈ S := by
  let b := a.comp P.toSubgroup.subtype
  have hR : IsPGroup 2 b.range := P.isPGroup'.of_surjective b.rangeRestrict b.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := hR.exists_le_sylow
  obtain ⟨e, he⟩ := exists_smul_eq D T S
  have hmap := congrArg (fun U : Sylow 2 D => (U : Subgroup D)) he
  rw [Sylow.coe_subgroup_smul] at hmap
  refine ⟨e, fun x => ?_⟩
  change (MulAut.conj e) (a x) ∈ S.toSubgroup
  rw [← hmap]
  exact Subgroup.mem_map_of_mem (MulAut.conj e).toMonoidHom (hT ⟨x, rfl⟩)

private theorem card_normalized_actions_le {D Q : Type}
    [Group D] [Finite D] [Group Q] [Finite Q] [Fact (Nat.Prime 2)] [Fact (Nat.Prime 3)]
    (hQ : Nat.card Q = 24) (P : Sylow 2 Q) (hP : Nat.card P = 8) (S : Sylow 2 D)
    (hS : Nat.card (P →* S) ≤ 1728) (hcube : Nat.card {x : D // x ^ 3 = 1} ≤ 729) :
    Nat.card {a : Q →* D // ∀ x : P, a x ∈ S} ≤ 1728 * 729 := by
  let R : Sylow 3 Q := default
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 8) hQ (by decide)).1
  let : IsCyclic R := isCyclic_of_prime_card hR
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := R)
  have hzorder : orderOf (z : Q) = 3 :=
    (Subgroup.orderOf_coe z).trans ((orderOf_eq_card_of_forall_mem_zpowers hz).trans hR)
  have hzpow : (z : Q) ^ 3 = 1 := by
    simpa only [hzorder] using pow_orderOf_eq_one (z : Q)
  have hzR : Subgroup.zpowers (z : Q) = R.toSubgroup :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property) (by
      rw [Nat.card_zpowers, hzorder, hR])
  have hcomp : P.toSubgroup.IsComplement' R.toSubgroup :=
    Subgroup.isComplement'_of_coprime (by rw [hP, hR, hQ]) (by rw [hP, hR]; decide)
  let : Finite (P →* S) :=
    Finite.of_injective (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let code (a : {a : Q →* D // ∀ x : P, a x ∈ S}) : (P →* S) × {x : D // x ^ 3 = 1} :=
    (((a.val.comp P.toSubgroup.subtype).codRestrict S.toSubgroup a.property),
      ⟨a.val z, by rw [← map_pow, hzpow, map_one]⟩)
  have hinj : Function.Injective code := by
    intro a b he
    have hp : P.toSubgroup ≤ a.val.eqLocus b.val := by
      intro x hx
      exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst he) ⟨x, hx⟩)
    have hr : R.toSubgroup ≤ a.val.eqLocus b.val := by
      rw [← hzR]
      exact Subgroup.zpowers_le.mpr (congrArg Subtype.val (congrArg Prod.snd he))
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    exact sup_le hp hr (hcomp.sup_eq_top.symm ▸ Subgroup.mem_top x)
  calc
    _ ≤ Nat.card ((P →* S) × {x : D // x ^ 3 = 1}) := Nat.card_le_card_of_injective code hinj
    _ ≤ _ := by rw [Nat.card_prod]; exact Nat.mul_le_mul hS hcube

private theorem elementary_extensions_over_twenty_four_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 24) :
    gWith (fun E => Nonempty (GroupExtension Kernel E Q)) 648 ≤ 34012224 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let D := MulAut Kernel
  let : Finite D := Finite.of_injective (fun e : D => (e : Kernel → Kernel)) DFunLike.coe_injective
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  let S : Sylow 2 D := default
  let e : D ≃* GL (Fin 3) (ZMod 3) := primeCoordinateMulAutEquivGL 3 3
  let T : Sylow 2 (GL (Fin 3) (ZMod 3)) := S.mapSurjective (f := e.toMonoidHom) e.surjective
  let eST : S ≃* T := S.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective
  obtain ⟨U, hU, hUsq⟩ := exists_sylow_two_ternary_three
  have hS : Nat.card S = 32 := (Nat.card_congr ((eST.trans (T.equiv U))).toEquiv).trans hU
  have hSsq : Nat.card {x : S // x ^ 2 = 1} = 12 :=
    (card_square_eq_one_congr (eST.trans (T.equiv U))).trans hUsq
  have hcube : Nat.card {x : D // x ^ 3 = 1} ≤ 729 := by
    refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)).le.trans
      card_cube_one_ternary_gl_three_le
    change x ^ 3 = 1 ↔ e x ^ 3 = 1
    rw [← map_pow, ← map_one (f := e), e.injective.eq_iff]
  have hP : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 3) hQ (by decide)).1
  obtain ⟨hR, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 8) hQ (by decide)
  have hHom : Nat.card (P →* S) ≤ 1728 :=
    card_hom_from_order_eight_le_of_sq_eq_one hP hS.le hSsq.le
  let A : Set (Q →* D) := fun a => ∀ x : P, a x ∈ S
  have hA : Nat.card A ≤ 1728 * 729 := card_normalized_actions_le hQ P hP S hHom hcube
  have hcop : Nat.Coprime (Nat.card Kernel) R.index := by rw [card_kernel, hi]; decide
  have h := gWith_abelian_extension_le_of_action_cover Kernel Q R.toSubgroup hR hcop A
    (fun _ E => normalized_action_cover P S E.quotientAction)
  rw [card_kernel, hQ] at h
  exact h.trans (Nat.mul_le_mul_right _ hA)

/-- At most 1,122,403,392 classes at order 648 have a normal elementary
abelian subgroup of order 27. -/
theorem gWith_elementary_twenty_seven_six_hundred_forty_eight_le :
    gWith (fun G : FiniteGrp.{0} =>
      ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 3))) 648 ≤
      1122403392 := by
  let A (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 24 ∧
    Nonempty (GroupExtension Kernel G Q)
  have hcover : classesWith (fun G : FiniteGrp.{0} =>
      ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Kernel)) 648 ⊆ classesWith A 648 := by
    rintro _ ⟨G, ⟨hG, N, hNorm, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hNorm
    have hN : Nat.card N = 27 := (Nat.card_congr e.toEquiv).trans card_kernel
    have hidx : Nat.card (G ⧸ N) = 24 := by
      have h := N.card_mul_index
      rw [N.index_eq_card, hN, hG] at h
      omega
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hidx,
      ⟨changeKernel e.symm (extensionOfQuotient N (MulEquiv.refl _))⟩⟩, rfl⟩
  have hA : gWith A 648 ≤ g 24 * 34012224 :=
    gWith_by_kernel_le (fun Q G => Nonempty (GroupExtension Kernel G Q)) 24 648 34012224
      (fun _ _ _ e ⟨E⟩ => ⟨changeQuotient e.symm E⟩) elementary_extensions_over_twenty_four_le
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hA.trans (Nat.mul_le_mul_right _ g_twenty_four_le_thirty_three))

end Erdos1160

/-- info: 'Erdos1160.gWith_elementary_twenty_seven_six_hundred_forty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_twenty_seven_six_hundred_forty_eight_le
