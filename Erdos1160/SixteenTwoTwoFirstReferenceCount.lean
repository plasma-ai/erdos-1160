module

public import Erdos1160.SixteenTwoTwoFirstSylowLabels
public import Erdos1160.SixteenTwoTwoFirstSylowTupleBounds
public import Erdos1160.RankThreeMarkedKernelChart

import all Erdos1160.SixteenTwoTwoFirstReferenceAbelianModel
import Erdos1160.AbelianExtensionTransfer
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RankSevenFrattiniAction

/-!
# The abelian reference contribution

Normalizing the kernel action gives one of the 866 elementary Sylow
images. Its basis fixes the three lift actions. The marked Frattini
condition leaves six relation coefficients in the subgroup of order 64.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Finset Subgroup

namespace Erdos1160

local notation "N" => SixteenTwoTwoFirstModel
local notation "K" => sixteenTwoTwoFirstMark
local notation "S" => sixteenTwoTwoFirstSylow
local notation "Q" => Multiplicative (Fin 3 → ZMod 2)

private def basisVector (i : Fin 3) : Q := Multiplicative.ofAdd (Pi.single i 1)

private def paddedVector (r : ℕ) (i : Fin 3) : Multiplicative (Fin r → ZMod 2) :=
  if h : i.val < r then Multiplicative.ofAdd (Pi.single ⟨i.val, h⟩ 1) else 1

private theorem binaryThree_card : Nat.card Q = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem binaryThree_sq (z : Q) : z ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • z.toAdd) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private def markedChart (α : Fin 3 → MulAut N) (P : FiniteGrp.{0}) : Prop :=
  ∃ (T : GroupExtension N P Q) (x : Fin 3 → P),
    (∀ j, T.rightHom (x j) = basisVector j) ∧
    (∀ j, T.conjAct (x j) = α j) ∧ Subgroup.map T.inl K = frattini P

private theorem markedChart_classes_le (α : Fin 3 → MulAut N) :
    gWith (markedChart α) 1024 ≤ 64 ^ 6 := by
  have h := gWith_rank_three_marked_kernel_chart_le (markedChart α) K α (by
    rintro P _ ⟨T, x, hx, hact, hmark⟩
    exact ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hx, hact, hmark⟩)
  rw [card_sixteenTwoTwoFirstMark] at h
  exact h

private theorem changeKernel_first_conjAct {P : Type} [Group P]
    (U : GroupExtension N P Q) (e : MulAut N) (g : P) :
    (changeKernel e.symm U).conjAct g = MulAut.conj e (U.conjAct g) := by
  apply MulEquiv.ext
  intro a
  apply (changeKernel e.symm U).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  change g * U.inl (e.symm a) * g⁻¹ = U.inl (e.symm ((MulAut.conj e) (U.conjAct g) a))
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, e.symm_apply_apply]
  exact (U.inl_conjAct_comm (e := g) (n := e.symm a)).symm

/-- A cover of elementary normalized images bounds the abelian reference classes. -/
theorem sixteenTwoTwo_first_reference_classes_le_of_sylow_images
    (F : Fin 866 → Subgroup S)
    (hF : ∀ H : Subgroup S, (∀ a : H, a ^ 2 = 1) → Nat.card H ≤ 8 → ∃ i, H = F i) :
    gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 0)) 1024 ≤ 866 * 64 ^ 6 := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let I := {i : Fin 866 // ∀ a : F i, a ^ 2 = 1}
  let : Fintype I := Fintype.ofFinite I
  choose r hq using fun i : I => Higman.finite_mulEquiv_binary_of_sq_eq_one i.property
  let q (i : I) : F i.1 ≃* Multiplicative (Fin (r i) → ZMod 2) := (hq i).some
  let acts (i : I) (j : Fin 3) : S := (q i).symm (paddedVector (r i) j)
  let α (i : I) (j : Fin 3) : MulAut N := (acts i j).val
  have hchart : ∀ P : FiniteGrp.{0}, Nat.card P = 1024 →
      SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 0) P →
      ∃ i : I, markedChart (α i) P := by
    rintro P _ ⟨T, hT, _⟩
    let U := changeKernel sixteenTwoTwoFirstEquiv.symm T
    have hU : Subgroup.map U.inl K = frattini P := by
      rw [sixteenTwoTwoFirstMark]
      exact (map_mark_of_changeKernel T (sixteenTwoTwoMarkedReference 0).extension.inl.range
        sixteenTwoTwoFirstEquiv).trans hT
    obtain ⟨e, ψ, hψ⟩ := exists_sixteenTwoTwoFirstSylow_action_normalization
      (IsPGroup.of_card (n := 3) (show Nat.card Q = 2 ^ 3 from binaryThree_card))
      U.quotientAction
    have hsq (a : ψ.range) : a ^ 2 = 1 := by
      obtain ⟨z, rfl⟩ := ψ.rangeRestrict_surjective a
      rw [← map_pow, binaryThree_sq, map_one]
    have hcard : Nat.card ψ.range ≤ 8 :=
      (Nat.card_le_card_of_surjective _ ψ.rangeRestrict_surjective).trans_eq binaryThree_card
    obtain ⟨i, hi⟩ := hF ψ.range hsq hcard
    let p : I := ⟨i, hi ▸ hsq⟩
    let u := (MulEquiv.subgroupCongr hi).trans (q p)
    obtain ⟨hlen, w, hw⟩ := exists_binary_action_coordinates ψ u
    have hcoord (j : Fin 3) : ψ (w (basisVector j)) = acts p j := by
      have hz : u (ψ.rangeRestrict (w (basisVector j))) = paddedVector (r p) j := by
        apply Multiplicative.toAdd.injective
        funext a
        change (u (ψ.rangeRestrict (w (Multiplicative.ofAdd (Pi.single j 1))))).toAdd a = _
        rw [hw]
        unfold paddedVector
        split
        · change (Pi.single j (1 : ZMod 2) : Fin 3 → ZMod 2) (Fin.castLE hlen a) =
            (Pi.single _ (1 : ZMod 2) : Fin (r p) → ZMod 2) a
          simp [Pi.single_apply, Fin.ext_iff]
        · change (Pi.single j (1 : ZMod 2) : Fin 3 → ZMod 2) (Fin.castLE hlen a) = 0
          apply Pi.single_eq_of_ne
          intro h
          have ha := congrArg Fin.val h
          change a.val = j.val at ha
          omega
      have h := congrArg (fun z => (((q p).symm z) : S)) hz
      change (((q p).symm (q p ((MulEquiv.subgroupCongr hi)
        (ψ.rangeRestrict (w (basisVector j)))))) : S) = _ at h
      rw [(q p).symm_apply_apply] at h
      exact h
    let V := changeKernel e.symm U
    let R := remarkExtensionQuotient V w.symm
    have hV : Subgroup.map V.inl K = frattini P := by
      have h := map_mark_of_changeKernel U K e
      rw [sixteenTwoTwoFirst_aut_preserves_mark e] at h
      exact h.trans hU
    choose x hx using fun j => U.rightHom_surjective (w (basisVector j))
    refine ⟨p, R, x, fun j => ?_, fun j => ?_, hV⟩
    · change w.symm (U.rightHom (x j)) = basisVector j
      rw [hx, w.symm_apply_apply]
    · rw [remarkExtensionQuotient_conjAct, changeKernel_first_conjAct,
        ← U.quotientAction_apply, hx]
      have h := DFunLike.congr_fun hψ (w (basisVector j))
      change (ψ (w (basisVector j))).val =
        (MulAut.conj e) (U.quotientAction (w (basisVector j))) at h
      rw [hcoord] at h
      exact h.symm
  have hcount : Fintype.card I ≤ 866 :=
    (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans_eq
      (Fintype.card_fin 866)
  calc
    _ ≤ ∑ i : I, gWith (markedChart (α i)) 1024 :=
      Higman.gWith_le_sum_of_order_cover _ hchart
    _ ≤ ∑ _ : I, 64 ^ 6 :=
      Finset.sum_le_sum fun i _ => markedChart_classes_le (α i)
    _ = Fintype.card I * 64 ^ 6 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

/-- The 866 elementary Sylow images give the abelian reference count. -/
theorem sixteenTwoTwo_first_reference_classes_le :
    gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 0)) 1024 ≤ 866 * 64 ^ 6 := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  obtain ⟨F, hF⟩ := exists_smallElementarySubgroup_cover_866
    (firstSylow_nonidentity_involutions_le sixteenTwoTwoFirstSylowLabelOf
      sixteenTwoTwoFirstSylowLabelOf_injective sixteenTwoTwoFirstSylowLabelOf_one
      sixteenTwoTwoFirstSylowLabelOf_mul)
    (firstSylow_independent_pairs_le sixteenTwoTwoFirstSylowLabelOf
      sixteenTwoTwoFirstSylowLabelOf_injective sixteenTwoTwoFirstSylowLabelOf_one
      sixteenTwoTwoFirstSylowLabelOf_mul)
    (firstSylow_independent_triples_le sixteenTwoTwoFirstSylowLabelOf
      sixteenTwoTwoFirstSylowLabelOf_injective sixteenTwoTwoFirstSylowLabelOf_one
      sixteenTwoTwoFirstSylowLabelOf_mul)
  exact sixteenTwoTwo_first_reference_classes_le_of_sylow_images F hF

end Erdos1160

/--
info: 'Erdos1160.sixteenTwoTwo_first_reference_classes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sixteenTwoTwo_first_reference_classes_le
