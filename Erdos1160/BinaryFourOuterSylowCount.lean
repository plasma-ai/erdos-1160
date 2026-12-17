module

public import Erdos1160.RankFiveOuterSylowCount
import all Erdos1160.PrimeIndexExtensionCount
import Erdos1160.ElementaryBinaryProductCensus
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
# Extension counts for a binary quotient of rank four
-/

@[expose] public section

open GroupExtension Finset Subgroup

namespace Erdos1160

private abbrev BinaryFour := Multiplicative (Fin 4 → ZMod 2)

private def binaryFourVector (i : Fin 4) : BinaryFour :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem binaryFour_square (q : BinaryFour) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private noncomputable def paddedBinaryFourVector (r : ℕ) (i : Fin 4) : Multiplicative (Fin r → ZMod 2) :=
  if hi : i.val < r then Multiplicative.ofAdd (Pi.single ⟨i.val, hi⟩ 1) else 1

private def MarkedRankFourExtension {N : Type} [Group N] (a : Fin 4 → MulAut N)
    (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P BinaryFour) (x : Fin 4 → P),
    (∀ i, S.rightHom (x i) = binaryFourVector i) ∧ ∀ i, S.conjAct (x i) = a i

private theorem cardinal_binaryFour : Nat.card BinaryFour = 2 ^ 4 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

private theorem marked_rank_four_chart_classes_le {N : Type} [Group N] [Finite N]
    (n : ℕ) (α : Fin 4 → MulAut N) :
    gWith (MarkedRankFourExtension α) n ≤ Nat.card (center N) ^ 10 := by
  have h := gWith_elementary_extension_chart_center_le (MarkedRankFourExtension α) n α (by
    rintro P _ ⟨T, x, hx, hact⟩
    exact ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hx, hact,
      fun i => binaryFour_square (T.rightHom (x i)), fun _ _ => mul_comm _ _⟩)
  rw [Fintype.card_fin, show Fintype.card (ElementarySwapPosition (Fin 4)) = 6 by decide +kernel] at h
  exact h

private theorem changeKernel_outer_conjAct {N P : Type} [Group N] [Group P]
    (T : GroupExtension N P BinaryFour) (a : MulAut N) (g : P) :
    (changeKernel a.symm T).conjAct g = MulAut.conj a (T.conjAct g) := by
  ext z
  apply (changeKernel a.symm T).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  change g * T.inl (a.symm z) * g⁻¹ = T.inl (a.symm ((MulAut.conj a) (T.conjAct g) z))
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, a.symm_apply_apply]
  exact (T.inl_conjAct_comm (e := g) (n := a.symm z)).symm

/-- A bound on each marked chart gives a bound on the full family
when its elementary outer images are covered inside one Sylow subgroup. -/
theorem binary_four_extension_classes_le_of_outer_sylow_images_of_marked_bound
    {N : Type} [Group N] [Finite N] (n : ℕ)
    (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range))
    {k b : ℕ} (F : Fin k → Subgroup S)
    (cover : ∀ H : Subgroup S, (∀ a : H, a ^ 2 = 1) → Nat.card H ≤ 16 → ∃ i, H = F i)
    (hbound : ∀ α : Fin 4 → MulAut N, gWith (fun P =>
      ∃ (T : GroupExtension N P (Multiplicative (Fin 4 → ZMod 2))) (x : Fin 4 → P),
        (∀ i, T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
          ∀ i, T.conjAct (x i) = α i) n ≤ b) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 4 → ZMod 2)))) n ≤
      k * b := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let π := QuotientGroup.mk' (innerRange N)
  let I := {i : Fin k // ∀ a : F i, a ^ 2 = 1}
  let : Fintype I := Fintype.ofFinite I
  choose r hq using fun i : I => Higman.finite_mulEquiv_binary_of_sq_eq_one i.property
  let q (i : I) : F i.1 ≃* Multiplicative (Fin (r i) → ZMod 2) := (hq i).some
  let act (i : I) (j : Fin 4) : S := (q i).symm (paddedBinaryFourVector (r i) j)
  choose α hα using fun (i : I) (j : Fin 4) => QuotientGroup.mk'_surjective (innerRange N)
    (act i j).val
  have hchart : ∀ P : FiniteGrp.{0}, Nat.card P = n →
      Nonempty (GroupExtension N P BinaryFour) → ∃ i : I, MarkedRankFourExtension (α i) P := by
    rintro P _ ⟨T⟩
    obtain ⟨φ, hφ⟩ := exists_extension_outer_action T
    obtain ⟨ψ, b, hb⟩ := exists_conj_hom_into_sylow (IsPGroup.of_card cardinal_binaryFour) S φ
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (innerRange N) b
    let U := changeKernel a.symm T
    have hψ (g : P) : (ψ (U.rightHom g)).val = π (U.conjAct g) := by
      change (ψ (T.rightHom g)).val = π ((changeKernel a.symm T).conjAct g)
      rw [changeKernel_outer_conjAct, MulAut.conj_apply, map_mul, map_mul, map_inv, ha, ← hφ]
      exact DFunLike.congr_fun hb (T.rightHom g)
    have hsq (a : ψ.range) : a ^ 2 = 1 := by
      obtain ⟨z, rfl⟩ := ψ.rangeRestrict_surjective a
      rw [← map_pow, binaryFour_square, map_one]
    have hcard : Nat.card ψ.range ≤ 16 :=
      (Nat.card_le_card_of_surjective _ ψ.rangeRestrict_surjective).trans_eq cardinal_binaryFour
    obtain ⟨i, hi⟩ := cover ψ.range hsq hcard
    let p : I := ⟨i, hi ▸ hsq⟩
    let u := (MulEquiv.subgroupCongr hi).trans (q p)
    obtain ⟨hlen, e, he⟩ := exists_binary_action_coordinates ψ u
    have hcoord (j : Fin 4) : ψ (e (binaryFourVector j)) = act p j := by
      have hw : u (ψ.rangeRestrict (e (binaryFourVector j))) = paddedBinaryFourVector (r p) j := by
        apply Multiplicative.toAdd.injective
        funext a
        change (u (ψ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single j 1))))).toAdd a = _
        rw [he]
        unfold paddedBinaryFourVector
        split
        · change (Pi.single j (1 : ZMod 2) : Fin 4 → ZMod 2) (Fin.castLE hlen a) =
            (Pi.single _ (1 : ZMod 2) : Fin (r p) → ZMod 2) a
          simp [Pi.single_apply, Fin.ext_iff]
        · change (Pi.single j (1 : ZMod 2) : Fin 4 → ZMod 2) (Fin.castLE hlen a) = 0
          apply Pi.single_eq_of_ne
          intro h
          have ha := congrArg Fin.val h
          change a.val = j.val at ha
          omega
      have h := congrArg (fun w => (((q p).symm w) : S)) hw
      change (((q p).symm (q p ((MulEquiv.subgroupCongr hi)
        (ψ.rangeRestrict (e (binaryFourVector j)))))) : S) = _ at h
      rw [(q p).symm_apply_apply] at h
      exact h
    choose y hy using fun j => U.rightHom_surjective (e (binaryFourVector j))
    have hmark (j : Fin 4) : π (α p j) = π (U.conjAct (y j)) := by
      rw [hα, ← hψ, hy, hcoord]
    choose x hx hact using fun j => exists_lift_with_outer_action U (y j) _ (hmark j)
    let V := remarkExtensionQuotient U e.symm
    refine ⟨p, V, x, fun j => ?_, fun j => ?_⟩
    · change e.symm (U.rightHom (x j)) = binaryFourVector j
      rw [hx, hy, e.symm_apply_apply]
    · rw [remarkExtensionQuotient_conjAct]
      exact hact j
  have hcount : Fintype.card I ≤ k :=
    (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans_eq
      (Fintype.card_fin k)
  calc
    _ ≤ ∑ i : I, gWith (MarkedRankFourExtension (α i)) n :=
      Higman.gWith_le_sum_of_order_cover _ hchart
    _ ≤ ∑ _ : I, b := Finset.sum_le_sum fun i _ => hbound (α i)
    _ = Fintype.card I * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

theorem binary_four_extensions_le_of_outer_sylow_card {N : Type} [Group N] [Finite N]
    (s k : ℕ) (hs : ∀ S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range), Nat.card S ≤ s)
    (hk : (∑ j : Fin 5, (∏ i : Fin j.val, (s - 2 ^ i.val)) / Higman.glCard j.val) ≤ k) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 4 → ZMod 2)))) 1024 ≤
      k * Nat.card (center N) ^ 10 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) := default
  let Small := {H : Subgroup S // (∀ a : H, a ^ 2 = 1) ∧ Nat.card H ≤ 16}
  let : Finite (Subgroup S) :=
    Finite.of_injective (fun H : Subgroup S => (H : Set S)) SetLike.coe_injective
  let e := Finite.equivFin Small
  let F (j : Fin k) : Subgroup S :=
    if h : j.val < Nat.card Small then (e.symm ⟨j.val, h⟩).val else ⊥
  have hcount : Nat.card Small ≤ k :=
    (card_elementarySubgroups_le_binary_product
      (hs S) 4).trans hk
  have hcover (H : Subgroup S) (hH : ∀ a : H, a ^ 2 = 1) (hc : Nat.card H ≤ 16) :
      ∃ i, H = F i := by
    let a : Small := ⟨H, hH, hc⟩
    let i := Fin.castLE hcount (e a)
    have hi : i.val < Nat.card Small := (e a).isLt
    refine ⟨i, ?_⟩
    change H = if h : i.val < Nat.card Small then (e.symm ⟨i.val, h⟩).val else ⊥
    rw [dite_eq_left hi]
    change H = (e.symm (e a)).val
    rw [e.symm_apply_apply]
  apply binary_four_extension_classes_le_of_outer_sylow_images_of_marked_bound 1024 S F hcover
  exact marked_rank_four_chart_classes_le 1024

end Erdos1160
