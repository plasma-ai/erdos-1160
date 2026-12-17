module

public import Erdos1160.CenterEightMovingSquares
import all Erdos1160.CenterEightMovingSquares
import all Erdos1160.RankFiveOuterSylowCount
import all Erdos1160.PrimeIndexExtensionCount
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
# Extension counts for the nine elementary-center kernel charts
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Finset Subgroup

namespace Erdos1160

private theorem rankFive_extensions_of_outer_sylow_cover
    {N : Type} [Group N] [Finite N] (n : ℕ)
    (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range))
    {k b : ℕ} (F : Fin k → Subgroup S)
    (cover : ∀ H : Subgroup S, (∀ a : H, a ^ 2 = 1) → Nat.card H ≤ 32 → ∃ i, H = F i)
    (hbound : ∀ α : Fin 5 → MulAut N,
      gWith (fun P => Group.rank P = 5 ∧ MarkedRankFiveExtension α P) n ≤ b) :
    gWith (fun P => Group.rank P = 5 ∧ Nonempty (GroupExtension N P BinaryFive)) n ≤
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
    _ ≤ ∑ i : I, gWith (fun P => Group.rank P = 5 ∧ MarkedRankFiveExtension (α i) P) n :=
      Higman.gWith_le_sum_of_order_cover _ (by
        rintro P hP ⟨hr, h⟩
        obtain ⟨i, hi⟩ := hchart P hP h
        exact ⟨i, hr, hi⟩)
    _ ≤ ∑ _ : I, b := Finset.sum_le_sum fun i _ => hbound (α i)
    _ = Fintype.card I * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

private theorem rankFive_centerEight_kernel_extensions_le {N : Type} [Group N] [Finite N]
    (s k w : ℕ) (hs : ∀ S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range), Nat.card S ≤ s)
    (hk : (∑ j : Fin 6, (∏ i : Fin j.val, (s - 2 ^ i.val)) / Higman.glCard j.val) ≤ k)
    (hmarked : ∀ α : Fin 5 → MulAut N, gWith (fun P => Group.rank P = 5 ∧ MarkedRankFiveExtension α P) 1024 ≤ w) :
    gWith (fun P => Group.rank P = 5 ∧ Nonempty (GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))) 1024 ≤
      k * w := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) := default
  let Small := {H : Subgroup S // (∀ a : H, a ^ 2 = 1) ∧ Nat.card H ≤ 32}
  let : Finite (Subgroup S) :=
    Finite.of_injective (fun H : Subgroup S => (H : Set S)) SetLike.coe_injective
  let e := Finite.equivFin Small
  let F (j : Fin k) : Subgroup S :=
    if h : j.val < Nat.card Small then (e.symm ⟨j.val, h⟩).val else ⊥
  have hcount : Nat.card Small ≤ k :=
    (card_elementarySubgroups_le_binary_product
      (hs S) 5).trans hk
  have hcover (H : Subgroup S) (hH : ∀ a : H, a ^ 2 = 1) (hc : Nat.card H ≤ 32) :
      ∃ i, H = F i := by
    let a : Small := ⟨H, hH, hc⟩
    let i := Fin.castLE hcount (e a)
    have hi : i.val < Nat.card Small := (e a).isLt
    refine ⟨i, ?_⟩
    change H = if h : i.val < Nat.card Small then (e.symm ⟨i.val, h⟩).val else ⊥
    rw [dite_eq_left hi]
    change H = (e.symm (e a)).val
    rw [e.symm_apply_apply]
  apply rankFive_extensions_of_outer_sylow_cover 1024 S F hcover
  exact hmarked

private def elementaryChartIndex (i : Fin 9) : Fin 21 := ⟨i.val + 12, by omega⟩

private def elementaryProfileBudget (i : Fin 9) : ℕ := if 7 ≤ i.val then 406148 else 29084

private theorem elementary_chart_bound (i : Fin 9) :
    gWith (fun P : FiniteGrp.{0} => Group.rank P = 5 ∧ Nonempty (GroupExtension
      (HigherRankCenterEightModel (elementaryChartIndex i)) P BinaryFive)) 1024 ≤
      elementaryProfileBudget i * (2 ^ 5 * 8 ^ 10) := by
  let j := elementaryChartIndex i
  let N := HigherRankCenterEightModel j
  obtain ⟨hN, hr, hz, hs⟩ := higherRankCenterEightChart_properties j
  have hsmall : ¬ j.val < 12 := by change ¬ i.val + 12 < 12; omega
  have he (z : center N) : z ^ 2 = 1 := by
    apply Subtype.ext
    by_contra h
    exact hsmall (hs.mpr ⟨z, h⟩)
  apply rankFive_centerEight_kernel_extensions_le (N := N) (if 7 ≤ i.val then 256 else 128)
    (elementaryProfileBudget i) (2 ^ 5 * 8 ^ 10)
  · intro S
    have h := four_mul_card_sylow_outer_of_order_thirty_two_center_eight_le hN hz S
    have hcond : (j = 6 ∨ 19 ≤ j.val) ↔ 7 ≤ i.val := by
      rw [Fin.ext_iff]
      change (i.val + 12 = 6 ∨ 19 ≤ i.val + 12) ↔ 7 ≤ i.val
      omega
    rw [hr, if_congr hcond rfl rfl] at h
    by_cases hi : 7 ≤ i.val
    · simp only [ite_eq_left hi] at h ⊢
      change 4 * Nat.card S ≤ 1024 at h
      exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 4)
    · simp only [ite_eq_right hi] at h ⊢
      change 4 * Nat.card S ≤ 512 at h
      exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 4)
  · by_cases h : 7 ≤ i.val
    · simp only [elementaryProfileBudget, ite_eq_left h]
      decide +kernel
    · simp only [elementaryProfileBudget, ite_eq_right h]
      decide +kernel
  · exact centerEight_rank_five_marked_le hN hz he

/-- The nine kernels whose center has exponent two. -/
def RankFiveHigherRankElementaryCenterEight (P : FiniteGrp.{0}) : Prop :=
  RankFiveHigherRankCenterEightFrattini P ∧ ¬ ∃ z : center (frattini P), (z : frattini P) ^ 2 ≠ 1

theorem order1024_rankFiveHigherRankElementaryCenterEight_le :
    gWith RankFiveHigherRankElementaryCenterEight 1024 ≤ 34905508452237312 := by
  let F (i : Fin 9) (P : FiniteGrp.{0}) := Group.rank P = 5 ∧ Nonempty (GroupExtension
    (HigherRankCenterEightModel (elementaryChartIndex i)) P BinaryFive)
  have hcover := Higman.gWith_le_sum_of_order_cover F (P := RankFiveHigherRankElementaryCenterEight)
    (n := 1024) (by
      rintro P hP ⟨hr, hz⟩
      obtain ⟨j, ⟨e⟩⟩ := higherRankCenterEight_frattini_chart_cover P hP hr
      have hj : ¬ j.val < 12 := fun h => hz ((centerEight_chart_large_center_square e).mpr h)
      let i : Fin 9 := ⟨j.val - 12, by omega⟩
      have he : elementaryChartIndex i = j := Fin.ext (by change j.val - 12 + 12 = j.val; omega)
      refine ⟨i, hr.1, ?_⟩
      rw [he]
      exact higherRankCenterEight_extension_of_chart hP hr.1 e)
  exact (hcover.trans (sum_le_sum fun i _ => elementary_chart_bound i)).trans_eq (by decide +kernel)

/-- The full rank-three and rank-four kernel family with center of order eight. -/
theorem order1024_rankFiveHigherRankCenterEightFrattini_le :
    gWith RankFiveHigherRankCenterEightFrattini 1024 ≤ 833230115054813184 := by
  classical
  let F (i : Fin 2) (P : FiniteGrp.{0}) := if i = 0 then RankFiveHigherRankNonElementaryCenterEight P
    else RankFiveHigherRankElementaryCenterEight P
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankFiveHigherRankCenterEightFrattini)
    (n := 1024) (by
      intro P _ hr
      by_cases hz : ∃ z : center (frattini P), (z : frattini P) ^ 2 ≠ 1
      · exact ⟨0, ⟨hr, hz⟩⟩
      · exact ⟨1, ⟨hr, hz⟩⟩)
  simp [Fin.sum_univ_two, F] at h
  exact h.trans (Nat.add_le_add order1024_rankFiveHigherRankNonElementaryCenterEight_le
    order1024_rankFiveHigherRankElementaryCenterEight_le)

end Erdos1160
