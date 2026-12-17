module

public import Erdos1160.CoupledNormalizedActiveLiftCount
public import Erdos1160.Order1536NoncentralRankSeven
public import Erdos1160.Order1536RankSixCyclicFrattini
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.Order1536RankSixCyclicFrattini
import all Erdos1160.Order1536RankSixCyclicFrattiniActionRange

/-!
# Cyclic noncentral Frattini subgroups at rank seven

A cyclic Frattini subgroup of order eight cannot admit multiplication by
three. The other two nontrivial actions give different bounds on the
normalized lift data.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

/-- Rank seven with a noncentral cyclic Frattini subgroup of order eight. -/
def RankSevenCyclicNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 7 ∧ Nonempty ((frattini P) ≃* CyclicKernelEight) ∧ ¬ frattini P ≤ center P

private theorem cyclicEight_lift_square_of_binary {P Q : Type*} [Group P] [Group Q]
    (S : GroupExtension CyclicKernelEight P Q) (hQ : ∀ q : Q, q ^ 2 = 1) (y : P) :
    ∃ a : CyclicKernelEight, y ^ 2 = S.inl a := by
  have hy : y ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (hQ (S.rightHom y)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
  exact ⟨a, ha.symm⟩

private theorem cyclicEight_swap_of_commutative_quotient {P Q : Type*} [Group P] [CommGroup Q]
    (S : GroupExtension CyclicKernelEight P Q) (x y : P) :
    ∃ b : CyclicKernelEight, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem cyclicEight_no_multiplier_three_of_binary {P Q : Type*} [Group P] [Finite P] [CommGroup Q]
    (hp : IsPGroup 2 P) (S : GroupExtension CyclicKernelEight P Q) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    S.conjAct x ≠ cyclicEightUnitAut 1 := by
  intro hx
  obtain ⟨a₀, ha₀⟩ := cyclicEight_lift_square_of_binary S hQ x
  let K := cyclicEightParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := cyclicEightUnitAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    change cyclicEightParity b = 1 at hb
    change cyclicEightParity (S.conjAct y b) = 1
    rw [← hi]
    exact (cyclicEightParity_mul_unit i b).trans hb⟩
  have hsquare (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := cyclicEight_lift_square_of_binary S hQ y
    rw [ha]
    apply Subgroup.mem_map_of_mem
    rw [MonoidHom.mem_ker]
    by_cases ht : S.conjAct y = 1
    · obtain ⟨b, hb⟩ := cyclicEight_swap_of_commutative_quotient S x y
      have hn := activeSwap_mem_norm_ker S x y _ hx ht a₀ b ha₀ hb
      have hpair := activePairRelation_of_lifts S x y _ hx ht a b ha hb
      exact cyclicEight_active_pair_three_even a b hn hpair
    · obtain ⟨i, hi⟩ := cyclicEightUnitAut_surjective (S.conjAct y)
      have hi₀ : i ≠ 0 := fun h => ht (hi.symm.trans (h.symm ▸ cyclicEightUnitAut_zero))
      have hfix := fixed_square_of_active_lift S y a ha
      rw [← hi] at hfix
      exact cyclicEight_fixed_by_nonidentity_even i a hi₀ hfix
  let q := QuotientGroup.mk' K
  have hq (z : P ⧸ K) : z ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (y ^ 2)).mpr (hsquare y)
  have hinv (z : P ⧸ K) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hq z)
  have hcomm (y z : P) : q y * q z = q z * q y := by
    calc
      q y * q z = (q y * q z)⁻¹ := (hinv _).symm
      _ = (q z)⁻¹ * (q y)⁻¹ := mul_inv_rev _ _
      _ = q z * q y := by rw [hinv, hinv]
  have hFrattini := exponentTwoLayer_top_le_ker q hcomm (fun y => hq (q y))
  rw [exponentTwoLayer_top_eq_frattini hp, show q.ker = K from QuotientGroup.ker_mk' K] at hFrattini
  let a : CyclicKernelEight := Multiplicative.ofAdd 1
  have haΦ : S.inl a ∈ frattini P :=
    hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hFrattini haΦ
  have he : b = a := S.inl_injective hba
  exact (by decide +kernel : cyclicEightParity a ≠ 1) (he ▸ MonoidHom.mem_ker.mp hb)

private theorem rank_seven_cyclic_frattini_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (h : RankSevenCyclicNoncentralFrattini P) :
    ∃ i : Fin 4, (i = 2 ∨ i = 3) ∧ RankSevenActionChart CyclicKernelEight (cyclicEightUnitAut i) P := by
  obtain ⟨hr, ⟨u⟩, hn⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSevenBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 7 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hthree : cyclicEightUnitAut 1 ∉ φ.range := by
    intro ha
    obtain ⟨q, hq⟩ := MonoidHom.mem_range.mp ha
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    apply cyclicEight_no_multiplier_three_of_binary hp S rankSevenBinaryQuotient_square hS x
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
    exact hq
  have hproper : φ.range ≠ ⊤ := by
    intro ht
    exact hthree (ht ▸ Subgroup.mem_top _)
  have hle : Nat.card φ.range ≤ 2 := by
    have hl := Nat.mul_le_mul_left (Nat.card φ.range) (Subgroup.one_lt_index_of_ne_top hproper)
    rw [φ.range.card_mul_index, card_mulAut_cyclic_eight] at hl
    omega
  have hlo : 1 < Nat.card φ.range :=
    φ.range.one_lt_card_iff_ne_bot.mpr fun hf =>
      frattini_extension_action_ne_one S hS hn (MonoidHom.range_eq_bot_iff.mp hf)
  have hφ : Nat.card φ.range = 2 := by omega
  obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action 6 φ hφ
  have hαthree : α ≠ cyclicEightUnitAut 1 := fun hh =>
    hthree ⟨w (rankSevenVector 0), hfirst.trans hh⟩
  obtain ⟨i, rfl⟩ := cyclicEightUnitAut_surjective α
  have hi₀ : i ≠ 0 := fun hh => hα (hh.symm ▸ cyclicEightUnitAut_zero)
  have hi₁ : i ≠ 1 := fun hh => hαthree (congrArg cyclicEightUnitAut hh)
  have hi : i = 2 ∨ i = 3 :=
    (by decide : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → j = 2 ∨ j = 3) i hi₀ hi₁
  choose x hx using fun j : Fin 7 => S.rightHom_surjective (w (rankSevenVector j))
  let T := remarkExtensionQuotient S w.symm
  have hT (j : Fin 7) : T.rightHom (x j) = Multiplicative.ofAdd (Pi.single j 1) := by
    change w.symm (S.rightHom (x j)) = rankSevenVector j
    rw [hx j, w.symm_apply_apply]
  have hact (j : Fin 7) : T.conjAct (x j) = φ (w (rankSevenVector j)) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x j)) = _
    rw [hx j]
  exact ⟨i, hi, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    (hact 0).trans hfirst, fun j hj => (hact j).trans (hrest j hj)⟩

private theorem rank_seven_passive_swaps_card : Nat.card (SingleActivePassiveSwapPosition 6) = 15 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem rank_seven_cyclic_multiplier_five_classes_le :
    gWith (RankSevenActionChart CyclicKernelEight (cyclicEightUnitAut 2)) 1024 ≤ 2 ^ 44 := by
  have hne : cyclicEightUnitAut 2 ≠ 1 := fun hh =>
    (by decide : (2 : Fin 4) ≠ 0) (cyclicEightUnitAut_injective (hh.trans cyclicEightUnitAut_zero.symm))
  have hf := card_fixed_automorphism_order_eight_le cyclicEight_card _ hne
  have h := gWith_coupled_active_lifts_le_of_norm_bound
    (RankSevenActionChart CyclicKernelEight (cyclicEightUnitAut 2)) 1024 6 4 1
    (cyclicEightUnitAut 2) hne (cyclicEightUnitAut_sq 2) hf cyclicEightUnitAut_five_norm_ker_le
    rankSevenBinaryQuotient_square (fun _ _ hP => hP)
  rw [rank_seven_passive_swaps_card] at h
  exact h

private theorem rank_seven_cyclic_inversion_classes_le :
    gWith (RankSevenActionChart CyclicKernelEight (cyclicEightUnitAut 3)) 1024 ≤ 2 ^ 28 := by
  have h := gWith_coupled_active_lifts_le_of_small_fixed
    (RankSevenActionChart CyclicKernelEight (cyclicEightUnitAut 3)) 1024 6
    cyclicEight_card (cyclicEightUnitAut 3) (cyclicEightUnitAut_sq 3)
    (cyclicEightUnitAut_fixed_le 3 (Or.inr rfl))
    rankSevenBinaryQuotient_square (fun _ _ hP => hP)
  rw [rank_seven_passive_swaps_card] at h
  exact h

/-- The cyclic noncentral Frattini subgroups contribute at most
17,592,454,479,872 classes of groups of order 1024 and rank seven. -/
theorem order1024_rank_seven_cyclic_frattini_le :
    gWith RankSevenCyclicNoncentralFrattini 1024 ≤ 17592454479872 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankSevenActionChart CyclicKernelEight (cyclicEightUnitAut 2),
      RankSevenActionChart CyclicKernelEight (cyclicEightUnitAut 3)]
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankSevenCyclicNoncentralFrattini)
    (n := 1024) (by
      intro P hP hr
      obtain ⟨i, hi, hchart⟩ := rank_seven_cyclic_frattini_chart_cover P hP hr
      rcases hi with rfl | rfl
      · exact ⟨0, hchart⟩
      · exact ⟨1, hchart⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add rank_seven_cyclic_multiplier_five_classes_le
    rank_seven_cyclic_inversion_classes_le)

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_seven_cyclic_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_seven_cyclic_frattini_le
