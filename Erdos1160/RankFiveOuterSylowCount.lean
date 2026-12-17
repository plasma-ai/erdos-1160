module

public import Erdos1160.RankFiveOuterImageCount
public import Mathlib.GroupTheory.Sylow

import all Erdos1160.RankFiveOuterImageCount
import all Erdos1160.RankFiveNonabelianFrattiniCount
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.ElementaryExtensionCenterBound
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalAbelianHallCount
import Erdos1160.RankSevenFrattiniAction

/-!
# Rank-five extension counts from a fixed outer Sylow subgroup

A kernel change conjugates the outer action into the fixed Sylow subgroup.
The image basis and lift corrections then give one ordered chart per image.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Finset Subgroup

namespace Erdos1160

private theorem cardinal_binaryFive : Nat.card BinaryFive = 2 ^ 5 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

private theorem marked_rank_five_chart_classes_le {N : Type} [Group N] [Finite N]
    (n : ℕ) (α : Fin 5 → MulAut N) :
    gWith (MarkedRankFiveExtension α) n ≤ Nat.card (center N) ^ 15 := by
  have h := gWith_elementary_extension_chart_center_le (MarkedRankFiveExtension α) n α (by
    rintro P _ ⟨T, x, hx, hact⟩
    exact ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hx, hact,
      fun i => binaryFive_square (T.rightHom (x i)), fun _ _ => mul_comm _ _⟩)
  rw [Fintype.card_fin, show Fintype.card (ElementarySwapPosition (Fin 5)) = 10 by decide +kernel] at h
  exact h

private theorem changeKernel_outer_conjAct {N P : Type} [Group N] [Group P]
    (T : GroupExtension N P BinaryFive) (a : MulAut N) (g : P) :
    (changeKernel a.symm T).conjAct g = MulAut.conj a (T.conjAct g) := by
  ext z
  apply (changeKernel a.symm T).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  change g * T.inl (a.symm z) * g⁻¹ = T.inl (a.symm ((MulAut.conj a) (T.conjAct g) z))
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, a.symm_apply_apply]
  exact (T.inl_conjAct_comm (e := g) (n := a.symm z)).symm

/-- A bound on each marked chart gives a bound on the full family
when its elementary outer images are covered inside one Sylow subgroup. -/
theorem binary_five_extension_classes_le_of_outer_sylow_images_of_marked_bound
    {N : Type} [Group N] [Finite N] (n : ℕ)
    (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range))
    {k b : ℕ} (F : Fin k → Subgroup S)
    (cover : ∀ H : Subgroup S, (∀ a : H, a ^ 2 = 1) → Nat.card H ≤ 32 → ∃ i, H = F i)
    (hbound : ∀ α : Fin 5 → MulAut N, gWith (fun P =>
      ∃ (T : GroupExtension N P (Multiplicative (Fin 5 → ZMod 2))) (x : Fin 5 → P),
        (∀ i, T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
          ∀ i, T.conjAct (x i) = α i) n ≤ b) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))) n ≤
      k * b := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let π := QuotientGroup.mk' (innerRange N)
  let I := {i : Fin k // ∀ a : F i, a ^ 2 = 1}
  let : Fintype I := Fintype.ofFinite I
  choose r hq using fun i : I => Higman.finite_mulEquiv_binary_of_sq_eq_one i.property
  let q (i : I) : F i.1 ≃* Multiplicative (Fin (r i) → ZMod 2) := (hq i).some
  let act (i : I) (j : Fin 5) : S := (q i).symm (paddedBinaryVector (r i) j)
  choose α hα using fun (i : I) (j : Fin 5) => QuotientGroup.mk'_surjective (innerRange N)
    (act i j).val
  have hchart : ∀ P : FiniteGrp.{0}, Nat.card P = n →
      Nonempty (GroupExtension N P BinaryFive) → ∃ i : I, MarkedRankFiveExtension (α i) P := by
    rintro P _ ⟨T⟩
    obtain ⟨φ, hφ⟩ := exists_extension_outer_action T
    obtain ⟨ψ, b, hb⟩ := exists_conj_hom_into_sylow (IsPGroup.of_card cardinal_binaryFive) S φ
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (innerRange N) b
    let U := changeKernel a.symm T
    have hψ (g : P) : (ψ (U.rightHom g)).val = π (U.conjAct g) := by
      change (ψ (T.rightHom g)).val = π ((changeKernel a.symm T).conjAct g)
      rw [changeKernel_outer_conjAct, MulAut.conj_apply, map_mul, map_mul, map_inv, ha, ← hφ]
      exact DFunLike.congr_fun hb (T.rightHom g)
    have hsq (a : ψ.range) : a ^ 2 = 1 := by
      obtain ⟨z, rfl⟩ := ψ.rangeRestrict_surjective a
      rw [← map_pow, binaryFive_square, map_one]
    have hcard : Nat.card ψ.range ≤ 32 :=
      (Nat.card_le_card_of_surjective _ ψ.rangeRestrict_surjective).trans_eq cardinal_binaryFive
    obtain ⟨i, hi⟩ := cover ψ.range hsq hcard
    let p : I := ⟨i, hi ▸ hsq⟩
    let u := (MulEquiv.subgroupCongr hi).trans (q p)
    obtain ⟨hlen, e, he⟩ := exists_binary_action_coordinates ψ u
    have hcoord (j : Fin 5) : ψ (e (binaryFiveVector j)) = act p j := by
      have hw : u (ψ.rangeRestrict (e (binaryFiveVector j))) = paddedBinaryVector (r p) j := by
        apply Multiplicative.toAdd.injective
        funext a
        change (u (ψ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single j 1))))).toAdd a = _
        rw [he]
        unfold paddedBinaryVector
        split
        · change (Pi.single j (1 : ZMod 2) : Fin 5 → ZMod 2) (Fin.castLE hlen a) =
            (Pi.single _ (1 : ZMod 2) : Fin (r p) → ZMod 2) a
          simp [Pi.single_apply, Fin.ext_iff]
        · change (Pi.single j (1 : ZMod 2) : Fin 5 → ZMod 2) (Fin.castLE hlen a) = 0
          apply Pi.single_eq_of_ne
          intro h
          have ha := congrArg Fin.val h
          change a.val = j.val at ha
          omega
      have h := congrArg (fun w => (((q p).symm w) : S)) hw
      change (((q p).symm (q p ((MulEquiv.subgroupCongr hi)
        (ψ.rangeRestrict (e (binaryFiveVector j)))))) : S) = _ at h
      rw [(q p).symm_apply_apply] at h
      exact h
    choose y hy using fun j => U.rightHom_surjective (e (binaryFiveVector j))
    have hmark (j : Fin 5) : π (α p j) = π (U.conjAct (y j)) := by
      rw [hα, ← hψ, hy, hcoord]
    choose x hx hact using fun j => exists_lift_with_outer_action U (y j) _ (hmark j)
    let V := remarkExtensionQuotient U e.symm
    refine ⟨p, V, x, fun j => ?_, fun j => ?_⟩
    · change e.symm (U.rightHom (x j)) = binaryFiveVector j
      rw [hx, hy, e.symm_apply_apply]
    · rw [remarkExtensionQuotient_conjAct]
      exact hact j
  have hcount : Fintype.card I ≤ k :=
    (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans_eq
      (Fintype.card_fin k)
  calc
    _ ≤ ∑ i : I, gWith (MarkedRankFiveExtension (α i)) n :=
      Higman.gWith_le_sum_of_order_cover _ hchart
    _ ≤ ∑ _ : I, b := Finset.sum_le_sum fun i _ => hbound (α i)
    _ = Fintype.card I * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

/-- A cover of elementary subgroups in one outer Sylow subgroup bounds
the rank-five binary extensions of a fixed kernel. -/
theorem binary_five_extension_classes_le_of_outer_sylow_images {N : Type} [Group N] [Finite N]
    (n : ℕ) (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range))
    {k : ℕ} (F : Fin k → Subgroup S)
    (cover : ∀ H : Subgroup S, (∀ a : H, a ^ 2 = 1) → Nat.card H ≤ 32 → ∃ i, H = F i) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))) n ≤
      k * Nat.card (center N) ^ 15 :=
  binary_five_extension_classes_le_of_outer_sylow_images_of_marked_bound n S F cover
    (marked_rank_five_chart_classes_le n)

end Erdos1160
