module

public import Erdos1160.RankFiveFourTwoTwoNormalizedActions
public import Erdos1160.RankFiveFourTwoTwoShearMarking
public import Erdos1160.RankFiveMixedSixteenProjectedChart
public import Erdos1160.RankFiveMixedSixteenProjectedMarking

/-!
# Marked charts for the nontrivial projected action

The normalized matrix subgroup acts with a full bottom image. Its
eighty markings then give the prescribed pair of active line reads.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₅" => RankFiveInversionBinaryQuotient

local instance fourTwoTwoCoverFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance fourTwoTwoCoverDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

private theorem mixedNormalizedActionBottom_eq (i : Fin 16) :
    mixedNormalizedActionBottom i = mixedProjectedActionBottom i :=
  (by decide +kernel : ∀ j : Fin 16, mixedNormalizedActionBottom j = mixedProjectedActionBottom j) i

private theorem mixedNormalizedRead_row (i : Fin 5) (a : N₁₆) :
    mixedNormalizedRead (![1, 2, 0, 0, 0] i) a = rankFiveMixedProjectedRead i a :=
  (by decide +kernel : ∀ (j : Fin 5) (z : N₁₆),
    mixedNormalizedRead (![1, 2, 0, 0, 0] j) z = rankFiveMixedProjectedRead j z) i a

/-- The projected branch with one prescribed marking. -/
def RankFiveFourTwoTwoProjectedChart (j : Fin 80) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₁₆ P Q₅) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    ∀ i, S.conjAct (x i) = mixedNormalizedAut (mixedProjectedActionRow j i)

/-- The canonical row places precisely the two prescribed line actions
at indices zero and one. -/
theorem mixed_projected_action_chart_read (j : Fin 80) (i : Fin 5) (a : N₁₆) :
    (mixedNormalizedAut (mixedProjectedActionRow j i) a).toAdd.2 0 =
      a.toAdd.2 0 + rankFiveMixedProjectedRead i a := by
  change mixedNormalizedLine (mixedNormalizedAut (mixedProjectedActionRow j i) a) =
    mixedNormalizedLine a + rankFiveMixedProjectedRead i a
  rw [mixedNormalizedAut_line, mixedNormalizedActionBottom_eq, mixedProjectedActionRowBottom,
    mixedNormalizedRead_row]

/-- A Frattini extension with nontrivial plane action admits one of the
eighty normalized projected markings. -/
theorem exists_four_two_two_projected_chart_of_extension (P : FiniteGrp.{0})
    (hp : IsPGroup 2 P) (S : GroupExtension N₁₆ P Q₅) (hΦ : S.inl.range = frattini P)
    (hproj : ∃ (x : P) (d : ZMod 2) (b c : MixedSixteenPlane) (T : MixedSixteenTwoPlaneBasis), S.conjAct x = mixedSixteenFullAut d b c T ∧
      T ≠ mixedSixteenPlaneIdentity) :
    ∃ j : Fin 80, RankFiveFourTwoTwoProjectedChart j P := by
  obtain ⟨U, hΦU, y, e, f, g, hy⟩ := exists_four_two_two_shear_marking S hΦ hproj
  have hcover (x : P) : ∃ i, U.conjAct x = mixedNormalizedAut i := by
    obtain ⟨d, b, c, T, hx, hb, hc, hT⟩ := four_two_two_actions_of_shear_marking U y e f g hy x
    obtain ⟨i, hi, _⟩ := mixedNormalizedAut_of_fullAut d b c T hb hc hT
    exact ⟨i, hx.trans hi⟩
  let H := mixedNormalizedActionSet U mixedNormalizedAut
  have hH (i : Fin 16) : i ∈ H ↔ ∃ x : P, U.conjAct x = mixedNormalizedAut i :=
    mem_mixedNormalizedActionSet U mixedNormalizedAut i
  have hnonzero : ∃ i ∈ H, mixedNormalizedActionBottom i ≠ 0 := by
    have hsq : mixedSixteenFullAut e f g mixedSixteenPlaneShear ^ 2 = 1 := by
      rw [← hy, U.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, ← map_pow,
        rankFiveInversionBinaryQuotient_square, map_one]
    obtain ⟨hf, hg⟩ := mixedSixteenFullAut_shear_involution_rows e f g hsq
    obtain ⟨i, hi, hne⟩ := mixedNormalizedAut_of_fullAut e f g mixedSixteenPlaneShear hf hg
      (Or.inr rfl)
    exact ⟨i, (hH i).mpr ⟨y, hy.trans hi⟩, hne rfl⟩
  have hbottom : H.image mixedProjectedActionBottom = Finset.univ := by
    have h := mixed_normalized_action_bottom_surjective hp U hΦU mixedNormalizedAut
      mixedNormalizedAut_zero mixedNormalizedAut_xor hcover hnonzero
      mixedNormalizedAut_line mixedNormalizedAut_parity mixedNormalizedAut_other
    change H.image mixedNormalizedActionBottom = _ at h
    rwa [show mixedNormalizedActionBottom = mixedProjectedActionBottom from
      funext mixedNormalizedActionBottom_eq] at h
  have hrange (i : Fin 16) : i ∈ H ↔ mixedNormalizedAut i ∈ U.quotientActionOfCommKernel.range := by
    rw [hH]
    constructor
    · rintro ⟨x, hx⟩
      rw [U.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply] at hx
      exact ⟨U.rightHom x, hx⟩
    · rintro ⟨q, hq⟩
      obtain ⟨x, hx⟩ := U.rightHom_surjective q
      refine ⟨x, ?_⟩
      rw [U.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
      exact hq
  obtain ⟨j, V, x, hword, hact⟩ := exists_mixedProjectedActionMarkedLifts U mixedNormalizedAut
    mixedNormalizedAut_injective mixedNormalizedAut_zero mixedNormalizedAut_xor
    (fun x => (hcover x).imp fun _ h => h.symm) H hrange hbottom
  exact ⟨j, V, x, hword, hact⟩

end Erdos1160

/-- info: 'Erdos1160.exists_four_two_two_projected_chart_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_four_two_two_projected_chart_of_extension
