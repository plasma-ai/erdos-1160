module

public import Erdos1160.Order1024RankFiveRankTwoCenterEight
public import Erdos1160.OrderThirtyTwoOuterSylowRankBound
public import Erdos1160.ElementaryBinaryProductCensus
public import Erdos1160.RankFiveOuterSylowCount

import all Erdos1160.ElementaryExtensionNormalizedSquareCount
import all Erdos1160.PrimeIndexExtensionCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.InnerAutomorphismQuotient
import Mathlib.Data.Fin.VecNotation

/-!
# Counting rank-two Frattini kernels with center of order eight

There are at most 374 elementary image subgroups in the relevant outer
Sylow group. Square normalization bounds each of five square coordinates
by four, and ten swaps are bounded by the center.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Subgroup

namespace Erdos1160

private theorem card_rankTwoCenterEight_sylow_outer_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (hd : Group.rank N = 2) (hZ : Nat.card (center N) = 8)
    (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)) :
    Nat.card S ≤ 32 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let J := (MulAut.conj : N →* MulAut N).range
  let π := QuotientGroup.mk' J
  let P := S.toSubgroup.comap π
  have hJ : IsPGroup 2 J := (IsPGroup.of_card (n := 5) hN).of_surjective
    (MulAut.conj : N →* MulAut N).rangeRestrict
    (MulAut.conj : N →* MulAut N).rangeRestrict_surjective
  have hker : IsPGroup 2 π.ker := by
    change IsPGroup 2 (QuotientGroup.mk' J).ker
    rw [QuotientGroup.ker_mk']
    exact hJ
  obtain ⟨T, hPT⟩ := (S.isPGroup'.comap_of_ker_isPGroup π hker).exists_le_sylow
  let f : P →* S := (π.comp P.subtype).codRestrict S.toSubgroup (fun x => x.property)
  have hf : Function.Surjective f := by
    intro s
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective J s.val
    have haP : a ∈ P := by
      change π a ∈ S.toSubgroup
      rw [ha]
      exact s.property
    exact ⟨⟨a, haP⟩, Subtype.ext ha⟩
  have hfRange : Nat.card f.range = Nat.card S := by
    rw [MonoidHom.range_eq_top.mpr hf, Nat.card_congr Subgroup.topEquiv.toEquiv]
  let ι : J → f.ker := fun a => by
    have ha : π a.val = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
    have haP : a.val ∈ P := by
      change π a.val ∈ S.toSubgroup
      rw [ha]
      exact S.toSubgroup.one_mem
    refine ⟨⟨a.val, haP⟩, MonoidHom.mem_ker.mpr ?_⟩
    exact Subtype.ext ha
  have hι : Function.Injective ι := fun a b h =>
    Subtype.ext (congrArg (fun w : f.ker => w.val.val) h)
  have hcenter : Nat.card (center N) * Nat.card J = 32 := by
    rw [← ker_conj_eq_center N, ← hN]
    exact Subgroup.card_ker_mul_card_range (MulAut.conj : N →* MulAut N)
  have hJcard : Nat.card J = 4 := by
    rw [hZ] at hcenter
    omega
  have hsize : Nat.card J * Nat.card S ≤ 128 := calc
    _ ≤ Nat.card f.ker * Nat.card f.range :=
      Nat.mul_le_mul (Nat.card_le_card_of_injective ι hι) hfRange.ge
    _ = Nat.card P := Subgroup.card_ker_mul_card_range f
    _ ≤ Nat.card T := Nat.card_le_card_of_injective (Subgroup.inclusion hPT)
      (Subgroup.inclusion_injective hPT)
    _ ≤ _ := by
      simpa only [hd, show 2 ^ ((5 - 2) * 2 + (2 : ℕ).choose 2) = 128 by decide +kernel]
        using card_sylow_mulAut_order_thirty_two_le_by_rank hN T
  rw [hJcard] at hsize
  omega

private theorem rankTwoCenterEight_kernel_extensions_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (hd : Group.rank N = 2) (hZ : Nat.card (center N) = 8)
    (hZsq : ∃ z : center N, (z : N) ^ 2 ≠ 1) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))) 1024 ≤
      374 * (4 ^ 5 * 8 ^ 10) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) := default
  let Small := {H : Subgroup S // (∀ a : H, a ^ 2 = 1) ∧ Nat.card H ≤ 32}
  let : Finite (Subgroup S) :=
    Finite.of_injective (fun H : Subgroup S => (H : Set S)) SetLike.coe_injective
  let e := Finite.equivFin Small
  let F (j : Fin 374) : Subgroup S :=
    if h : j.val < Nat.card Small then (e.symm ⟨j.val, h⟩).val else ⊥
  have hk : Nat.card Small ≤ 374 :=
    (card_elementarySubgroups_le_binary_product
      (card_rankTwoCenterEight_sylow_outer_le hN hd hZ S) 5).trans_eq (by decide +kernel)
  have hcover (H : Subgroup S) (hH : ∀ a : H, a ^ 2 = 1) (hc : Nat.card H ≤ 32) :
      ∃ i, H = F i := by
    let a : Small := ⟨H, hH, hc⟩
    let i := Fin.castLE hk (e a)
    have hi : i.val < Nat.card Small := (e a).isLt
    refine ⟨i, ?_⟩
    change H = if h : i.val < Nat.card Small then (e.symm ⟨i.val, h⟩).val else ⊥
    rw [dite_eq_left hi]
    change H = (e.symm (e a)).val
    rw [e.symm_apply_apply]
  apply binary_five_extension_classes_le_of_outer_sylow_images_of_marked_bound 1024 S F hcover
  intro α
  exact marked_rank_five_chart_classes_le_of_center_eight_non_elementary 1024 α hZ hZsq

/-- A checked uniform charge for the nine remaining rank-two center-eight kernels. -/
theorem order1024_rankFiveRankTwoCenterEight_le :
    gWith RankFiveRankTwoCenterEightFrattini 1024 ≤ 3700956139094016 := by
  refine (gWith_order1024_rankFiveRankTwoCenterEight_le_of_chart_bounds
    (fun _ => 374 * (4 ^ 5 * 8 ^ 10)) ?_).trans_eq ?_
  · intro i
    obtain ⟨hN, hd, hZ, hZsq⟩ := rankFiveRankTwoCenterEightChart_properties i
    exact rankTwoCenterEight_kernel_extensions_le hN hd hZ hZsq
  · decide +kernel

/-- Count any order-1024 family by charging its rank-two center-eight part
and counting the remaining groups separately. -/
theorem order1024_le_of_rankTwoCenterEight_residual (P : FiniteGrp.{0} → Prop)
    (hrest : gWith (fun G => P G ∧ ¬ RankFiveRankTwoCenterEightFrattini G) 1024 ≤
      14607018445690806) : gWith P 1024 ≤ 18307974584784822 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankFiveRankTwoCenterEightFrattini, fun G => P G ∧ ¬ RankFiveRankTwoCenterEightFrattini G]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024) (P := P) (by
    intro G _ hG
    by_cases hC : RankFiveRankTwoCenterEightFrattini G
    · exact ⟨0, hC⟩
    · exact ⟨1, hG, hC⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add order1024_rankFiveRankTwoCenterEight_le
    hrest).trans_eq (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order1024_rankFiveRankTwoCenterEight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rankFiveRankTwoCenterEight_le

/-- info: 'Erdos1160.order1024_le_of_rankTwoCenterEight_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_le_of_rankTwoCenterEight_residual
