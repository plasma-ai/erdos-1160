module

public import Erdos1160.Order1024CenterEightChartCover
public import Erdos1160.Order1024RankFiveRankTwoCenterEightCount
import all Erdos1160.ElementaryExtensionNormalizedSquareCount
import all Erdos1160.RankFiveOuterSylowCount
import all Erdos1160.PrimeIndexExtensionCount

/-!
# Extension counts for the higher-rank kernels with center of order eight
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Subgroup Finset

namespace Erdos1160

/-- Passage to the outer group removes the four inner automorphisms. -/
theorem four_mul_card_sylow_outer_of_order_thirty_two_center_eight_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (hZ : Nat.card (center N) = 8)
    (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)) :
    4 * Nat.card S ≤ 2 ^ ((5 - Group.rank N) * Group.rank N + (Group.rank N).choose 2) := by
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
  rw [← hJcard]
  calc
    Nat.card J * Nat.card S ≤ Nat.card f.ker * Nat.card f.range :=
      Nat.mul_le_mul (Nat.card_le_card_of_injective ι hι) hfRange.ge
    _ = Nat.card P := Subgroup.card_ker_mul_card_range f
    _ ≤ Nat.card T := Nat.card_le_card_of_injective (Subgroup.inclusion hPT)
      (Subgroup.inclusion_injective hPT)
    _ ≤ _ := card_sylow_mulAut_order_thirty_two_le_by_rank hN T

private theorem centerEight_kernel_extensions_le {N : Type} [Group N] [Finite N]
    (s k w : ℕ) (hs : ∀ S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range), Nat.card S ≤ s)
    (hk : (∑ j : Fin 6, (∏ i : Fin j.val, (s - 2 ^ i.val)) / Higman.glCard j.val) ≤ k)
    (hmarked : ∀ α : Fin 5 → MulAut N, gWith (MarkedRankFiveExtension α) 1024 ≤ w) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))) 1024 ≤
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
  apply binary_five_extension_classes_le_of_outer_sylow_images_of_marked_bound 1024 S F hcover
  exact hmarked

/-- The first twelve charts have a central element with nontrivial square. -/
def RankFiveHigherRankNonElementaryCenterEight (P : FiniteGrp.{0}) : Prop :=
  RankFiveHigherRankCenterEightFrattini P ∧ ∃ z : center (frattini P), (z : frattini P) ^ 2 ≠ 1

private def nonElementaryProfileBudget (i : Fin 12) : ℕ := if i = 6 then 406148 else 29084

private theorem nonElementary_chart_bound (i : Fin 12) :
    let j := i.castLE (by decide : 12 ≤ 21)
    gWith (fun P : FiniteGrp.{0} => Nonempty (GroupExtension (HigherRankCenterEightModel j) P
      (Multiplicative (Fin 5 → ZMod 2)))) 1024 ≤ nonElementaryProfileBudget i * (4 ^ 5 * 8 ^ 10) := by
  let j := i.castLE (by decide : 12 ≤ 21)
  let N := HigherRankCenterEightModel j
  obtain ⟨hN, hr, hz, hs⟩ := higherRankCenterEightChart_properties j
  have hzsq := hs.mp (show j.val < 12 from i.isLt)
  apply centerEight_kernel_extensions_le (N := N) (if i = 6 then 256 else 128)
    (nonElementaryProfileBudget i) (4 ^ 5 * 8 ^ 10)
  · intro S
    have h := four_mul_card_sylow_outer_of_order_thirty_two_center_eight_le hN hz S
    have he : (j = 6 ∨ 19 ≤ j.val) ↔ i = 6 := by
      have hi := i.isLt
      change (i.castLE _ = 6 ∨ 19 ≤ i.val) ↔ i = 6
      simp only [Fin.ext_iff, Fin.val_castLE, Fin.isValue] at *
      omega
    rw [hr, if_congr he rfl rfl] at h
    by_cases hi : i = 6
    · simp only [ite_eq_left hi] at h ⊢
      change 4 * Nat.card S ≤ 1024 at h
      exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 4)
    · simp only [ite_eq_right hi] at h ⊢
      change 4 * Nat.card S ≤ 512 at h
      exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 4)
  · by_cases h : i = 6
    · simp only [nonElementaryProfileBudget, ite_eq_left h]
      decide +kernel
    · simp only [nonElementaryProfileBudget, ite_eq_right h]
      decide +kernel
  · intro α
    exact marked_rank_five_chart_classes_le_of_center_eight_non_elementary 1024 α hz hzsq

/-- A checked bound over the twelve nonelementary-center charts. -/
theorem order1024_rankFiveHigherRankNonElementaryCenterEight_le :
    gWith RankFiveHigherRankNonElementaryCenterEight 1024 ≤ 798324606602575872 := by
  let F (i : Fin 12) (P : FiniteGrp.{0}) := Nonempty (GroupExtension
    (HigherRankCenterEightModel (i.castLE (by decide : 12 ≤ 21))) P (Multiplicative (Fin 5 → ZMod 2)))
  have hcover := Higman.gWith_le_sum_of_order_cover F (P := RankFiveHigherRankNonElementaryCenterEight)
    (n := 1024) (by
      rintro P hP ⟨hr, hz⟩
      obtain ⟨i, ⟨e⟩⟩ := higherRankCenterEight_frattini_chart_cover P hP hr
      have hi := (centerEight_chart_large_center_square e).mp hz
      exact ⟨⟨i.val, hi⟩, higherRankCenterEight_extension_of_chart hP hr.1 e⟩)
  exact (hcover.trans (sum_le_sum fun i _ => nonElementary_chart_bound i)).trans_eq (by decide +kernel)

end Erdos1160
