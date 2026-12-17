module

public import Erdos1160.Order1024RankSixFourTwoTwoProjected
public import Erdos1160.RankSixFourTwoTwoInversionCount
public import Erdos1160.RankSixFourTwoTwoTopCharts
import all Erdos1160.Order1024RankSixFourTwoTwoProjected
import all Erdos1160.RankFiveMixedSixteenParityObstruction
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

/-!
# Rank-six groups with noncentral Frattini subgroup of type C4 × C2 × C2
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₆" => RankSixBinaryQuotient
local notation "W" => MixedSixteenPlane

local instance rankSixFourTwoTwoFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance rankSixFourTwoTwoDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

/-- Rank six with noncentral Frattini subgroup of type C4 × C2 × C2. -/
def RankSixFourTwoTwoNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty (frattini P ≃* N₁₆) ∧ ¬ frattini P ≤ center P

private def RankSixFourTwoTwoProjectedFrattini (P : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension N₁₆ P Q₆, S.inl.range = frattini P ∧
    ∃ (x : P) (d : ZMod 2) (b c : W) (U : MixedSixteenTwoPlaneBasis),
      S.conjAct x = mixedSixteenFullAut d b c U ∧ U ≠ mixedSixteenPlaneIdentity

private theorem rank_six_mixed_sixteen_frattini_parity_shift_eq_zero {P : Type} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension N₁₆ P Q₆) (hΦ : S.inl.range = frattini P)
    (c : P → W) (hact : ∀ x a, (S.conjAct x a).toAdd.2 = a.toAdd.2 + inversionSixteenParity a • c x) :
    ∀ x, c x = 0 := by
  have hex : ∃ a : N₁₆, parityHom a ≠ 1 :=
    ⟨Multiplicative.ofAdd (1, 0), by decide +kernel⟩
  obtain ⟨y, a, ha, hp'⟩ := rank_six_mixed_projected_character_has_nontrivial_square
    hp S hΦ parityHom hex (fun x a => automorphism_preserves_parity (S.conjAct x) a)
  have hpa : inversionSixteenParity a = 1 :=
    (by decide +kernel : ∀ z : N₁₆, parityHom z ≠ 1 → inversionSixteenParity z = 1) a hp'
  have hfix := congrArg (fun d : N₁₆ => d.toAdd.2) (fixed_square_of_active_lift S y a ha)
  rw [hact, hpa, one_smul] at hfix
  have hcy : c y = 0 := add_left_cancel (hfix.trans (add_zero _).symm)
  intro x
  obtain ⟨b, hb⟩ := extension_square_norm_deviation S y x a ha
  have hw := congrArg (fun z : N₁₆ => z.toAdd.2) hb
  change (S.conjAct x a).toAdd.2 + (-a.toAdd.2) = b.toAdd.2 + (S.conjAct y b).toAdd.2 at hw
  rw [hact, hact, hpa, one_smul, hcy, smul_zero, add_zero] at hw
  have hz : b.toAdd.2 + b.toAdd.2 = (0 : W) := by
    funext i
    exact CharTwo.add_self_eq_zero (b.toAdd.2 i)
  have hm : a.toAdd.2 + c x + -a.toAdd.2 = c x := by abel
  exact hm.symm.trans (hw.trans hz)

private theorem rankSixFourTwoTwo_extension_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (h : RankSixFourTwoTwoNoncentralFrattini P) :
    RankSixMixedSixteenInvertingFrattini P ∨ RankSixMixedSixteenTopCharts P ∨
      RankSixFourTwoTwoProjectedFrattini P := by
  classical
  obtain ⟨hrank, ⟨u⟩, hnoncentral⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* Q₆ := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← hrank]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  have hne : ∃ x : P, S.conjAct x ≠ 1 := by
    by_contra! htrivial
    apply hnoncentral
    intro n hn
    rw [← hΦ] at hn
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hn
    apply mem_center_iff.mpr
    intro x
    have he := S.inl_conjAct_comm (e := x) (n := a)
    rw [htrivial x, MulAut.one_apply] at he
    exact (eq_mul_inv_iff_mul_eq.mp he).symm
  choose d b c T hact using fun x : P => mixed_sixteen_automorphism_coordinates (S.conjAct x)
  by_cases he : ∃ x : P, T x ≠ mixedSixteenPlaneIdentity
  · obtain ⟨x, hT⟩ := he
    exact Or.inr (Or.inr ⟨S, hΦ, x, d x, b x, c x, T x, hact x, hT⟩)
  · have hT (x : P) : T x = mixedSixteenPlaneIdentity := not_ne_iff.mp (fun hx => he ⟨x, hx⟩)
    have hshift := rank_six_mixed_sixteen_frattini_parity_shift_eq_zero hp S hΦ c (by
      intro x a
      rw [hact, mixedSixteenFullAut_second, hT, mixedSixteenLinearMap_identity])
    have ht (x : P) : ∃ (d : ZMod 2) (b : W), S.conjAct x = mixedSixteenFullAut d b 0 mixedSixteenPlaneIdentity :=
      ⟨d x, b x, by rw [hact, hT, hshift]⟩
    rcases rankSixFourTwoTwo_top_chart_cover P S hΦ ht hne with hi | ht'
    · exact Or.inl hi
    · exact Or.inr (Or.inl ht')

/-- The complete noncentral C4 × C2 × C2 Frattini branch at order 1024. -/
theorem order1024_rank_six_four_two_two_noncentral_frattini_le :
    gWith RankSixFourTwoTwoNoncentralFrattini 1024 ≤ 8617010065833984 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![RankSixMixedSixteenInvertingFrattini,
    RankSixMixedSixteenTopCharts, RankSixFourTwoTwoProjectedFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankSixFourTwoTwoNoncentralFrattini) (n := 1024)
    (fun P hP h => by
      rcases rankSixFourTwoTwo_extension_cover P hP h with hi | ht | hp
      · exact ⟨0, hi⟩
      · exact ⟨1, ht⟩
      · exact ⟨2, hp⟩)
  refine h.trans ?_
  rw [Fin.sum_univ_three]
  have h₀ : gWith (F 0) 1024 ≤ 6785086255005696 := order1024_rank_six_mixed_sixteen_inverting_frattini_le
  have h₁ : gWith (F 1) 1024 ≤ 424548927275008 := gWith_rank_six_mixed_sixteen_top_charts_le 1024
  have h₂ : gWith (F 2) 1024 ≤ 1407374883553280 :=
    order1024_rank_six_four_two_two_projected_classes_le _ (fun _ _ hp => hp)
  exact (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_four_two_two_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_four_two_two_noncentral_frattini_le
