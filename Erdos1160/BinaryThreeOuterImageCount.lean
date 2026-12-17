module

public import Erdos1160.RankFiveNonabelianFrattiniCount
public import Mathlib.GroupTheory.Subgroup.Center
import all Erdos1160.RankFiveNonabelianFrattiniCount

import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.ElementaryExtensionCenterBound
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RankSevenFrattiniAction

/-!
# Rank-three extension counts from outer image profiles

Changing binary quotient coordinates chooses a fixed image basis. Changing
the lifts then chooses fixed outer representatives, leaving six central
relation fibres.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Finset Subgroup

namespace Erdos1160

private abbrev BinaryThree := Multiplicative (Fin 3 → ZMod 2)

private def binaryVector (i : Fin 3) : BinaryThree :=
  Multiplicative.ofAdd (Pi.single i 1)

private def paddedVector (r : ℕ) (i : Fin 3) : Multiplicative (Fin r → ZMod 2) :=
  if hi : i.val < r then Multiplicative.ofAdd (Pi.single ⟨i.val, hi⟩ 1) else 1

private theorem binaryThree_sq (z : BinaryThree) : z ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • z.toAdd) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private def threeOuterChart {N : Type} [Group N] (α : Fin 3 → MulAut N)
    (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P BinaryThree) (x : Fin 3 → P),
    (∀ i, S.rightHom (x i) = binaryVector i) ∧ ∀ i, S.conjAct (x i) = α i

private theorem threeOuterChart_classes_le {N : Type} [Group N] [Finite N]
    (n : ℕ) (α : Fin 3 → MulAut N) :
    gWith (threeOuterChart α) n ≤ Nat.card (center N) ^ 6 := by
  have h := gWith_elementary_extension_chart_center_le (threeOuterChart α) n α (by
    rintro P _ ⟨S, x, hx, hact⟩
    exact ⟨S, x, elementaryExtensionWord_bijective_of_binary_lifts S x hx, hact,
      fun i => binaryThree_sq (S.rightHom (x i)), fun _ _ => mul_comm _ _⟩)
  rw [Fintype.card_fin, show Fintype.card (ElementarySwapPosition (Fin 3)) = 3 by decide +kernel] at h
  exact h

/-- A list of possible outer images bounds the classes of extensions with
three binary quotient coordinates. -/
theorem binary_three_extension_classes_le_of_outer_image_cover {N : Type} [Group N] [Finite N]
    (n : ℕ) {k : ℕ} (F : Fin k → Subgroup (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range))
    (hF : ∀ φ : Multiplicative (Fin 3 → ZMod 2) →* (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range),
      ∃ i, φ.range = F i) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 3 → ZMod 2)))) n ≤
      k * Nat.card (center N) ^ 6 := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let π := QuotientGroup.mk' (innerRange N)
  let I := {i : Fin k // ∀ a : F i, a ^ 2 = 1}
  let : Fintype I := Fintype.ofFinite I
  choose r hq using fun i : I => Higman.finite_mulEquiv_binary_of_sq_eq_one i.property
  let q (i : I) : F i.1 ≃* Multiplicative (Fin (r i) → ZMod 2) := (hq i).some
  choose α hα using fun (i : I) (j : Fin 3) => QuotientGroup.mk'_surjective (innerRange N)
    (((q i).symm (paddedVector (r i) j)) : MulAut N ⧸ innerRange N)
  have hchart : ∀ P : FiniteGrp.{0}, Nat.card P = n →
      Nonempty (GroupExtension N P BinaryThree) → ∃ i : I, threeOuterChart (α i) P := by
    rintro P _ ⟨S⟩
    obtain ⟨φ, hφ⟩ := exists_extension_outer_action S
    have hsq (a : φ.range) : a ^ 2 = 1 := by
      obtain ⟨x, rfl⟩ := φ.rangeRestrict_surjective a
      rw [← map_pow, binaryThree_sq, map_one]
    obtain ⟨i, hi⟩ := hF φ
    let p : I := ⟨i, hi ▸ hsq⟩
    let u := (MulEquiv.subgroupCongr hi).trans (q p)
    obtain ⟨hlen, e, he⟩ := exists_binary_action_coordinates φ u
    have hcoord (j : Fin 3) : φ (e (binaryVector j)) =
        ((q p).symm (paddedVector (r p) j) : MulAut N ⧸ innerRange N) := by
      have hw : u (φ.rangeRestrict (e (binaryVector j))) = paddedVector (r p) j := by
        apply Multiplicative.toAdd.injective
        funext a
        change (u (φ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single j 1))))).toAdd a = _
        rw [he]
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
      have h := congrArg (fun w => (((q p).symm w) : MulAut N ⧸ innerRange N)) hw
      change (((q p).symm (q p ((MulEquiv.subgroupCongr hi)
        (φ.rangeRestrict (e (binaryVector j)))))) : MulAut N ⧸ innerRange N) = _ at h
      rw [(q p).symm_apply_apply] at h
      exact h
    choose y hy using fun j => S.rightHom_surjective (e (binaryVector j))
    have hmark (j : Fin 3) : π (α p j) = π (S.conjAct (y j)) := by
      rw [hα, ← hφ, hy, hcoord]
    choose x hx hact using fun j => exists_lift_with_outer_action S (y j) _ (hmark j)
    let T := remarkExtensionQuotient S e.symm
    refine ⟨p, T, x, fun j => ?_, fun j => ?_⟩
    · change e.symm (S.rightHom (x j)) = binaryVector j
      rw [hx, hy, e.symm_apply_apply]
    · rw [remarkExtensionQuotient_conjAct]
      exact hact j
  have hcount : Fintype.card I ≤ k :=
    (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans_eq
      (Fintype.card_fin k)
  calc
    _ ≤ ∑ i : I, gWith (threeOuterChart (α i)) n :=
      Higman.gWith_le_sum_of_order_cover _ hchart
    _ ≤ ∑ _ : I, Nat.card (center N) ^ 6 :=
      Finset.sum_le_sum fun i _ => threeOuterChart_classes_le n (α i)
    _ = Fintype.card I * Nat.card (center N) ^ 6 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

end Erdos1160
