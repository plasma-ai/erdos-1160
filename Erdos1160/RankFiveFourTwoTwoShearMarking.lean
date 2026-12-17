module

public import Erdos1160.RankFiveFourTwoTwoShearCoordinates
import Erdos1160.NormalizerSylowTwo

/-!
# Putting the projected action in shear coordinates

A change of elementary coordinates puts a nontrivial projected action
in shear form. Every other action commutes with it, restricting its
matrix and the two transverse entries.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₅" => RankFiveInversionBinaryQuotient
local notation "W" => MixedSixteenPlane

private def planeEmbed (y : W) : N₁₆ := Multiplicative.ofAdd (0, y)

private theorem planeEmbed_snd (y : W) : (planeEmbed y).toAdd.2 = y := rfl

private theorem planeEmbed_parity (y : W) : inversionSixteenParity (planeEmbed y) = 0 := by
  exact map_zero (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

private theorem projected_action_square_one {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₅) (x : P) : S.conjAct x ^ 2 = 1 := by
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, ← map_pow,
    rankFiveInversionBinaryQuotient_square, map_one]

private theorem projected_actions_commute {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₅) (x y : P) : Commute (S.conjAct x) (S.conjAct y) := by
  simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
  exact (Commute.all _ _).map S.quotientActionOfCommKernel

private theorem plane_square_one (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis)
    (hsq : mixedSixteenFullAut d b c T ^ 2 = 1) (y : W) :
    mixedSixteenLinearMap T (mixedSixteenLinearMap T y) = y := by
  rw [pow_two] at hsq
  have h := congrArg (fun e : MulAut N₁₆ => (e (planeEmbed y)).toAdd.2) hsq
  simpa only [mixedSixteenFullAut_mul_second, planeEmbed_snd, planeEmbed_parity,
    zero_smul, add_zero, MulAut.one_apply] using h

private theorem plane_commute (d e : ZMod 2) (b c f g : W) (T U : MixedSixteenTwoPlaneBasis)
    (hcomm : Commute (mixedSixteenFullAut d b c T) (mixedSixteenFullAut e f g U)) (y : W) :
    mixedSixteenLinearMap T (mixedSixteenLinearMap U y) =
      mixedSixteenLinearMap U (mixedSixteenLinearMap T y) := by
  have h := congrArg (fun k : MulAut N₁₆ => (k (planeEmbed y)).toAdd.2) hcomm.eq
  simpa only [mixedSixteenFullAut_mul_second, planeEmbed_snd, planeEmbed_parity,
    zero_smul, add_zero] using h

private theorem projected_changeKernel_conjAct_apply {N P Q : Type} [Group N] [Group P] [Group Q]
    (S : GroupExtension N P Q) (u : MulAut N) (x : P) (a : N) :
    (changeKernel u.symm S).conjAct x (u a) = u (S.conjAct x a) := by
  rw [conjAct_changeKernel_eq]
  change ((u⁻¹)⁻¹ * S.conjAct x * u⁻¹) (u a) = _
  rw [inv_inv]
  simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.symm_apply_apply]

/-- A nontrivially acting plane admits a marked shear after a change of
kernel coordinates. This change preserves the Frattini kernel. -/
theorem exists_four_two_two_shear_marking {P : Type} [Group P]
    (S : GroupExtension N₁₆ P Q₅) (hΦ : S.inl.range = frattini P)
    (hproj : ∃ (x : P) (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis), S.conjAct x = mixedSixteenFullAut d b c T ∧
      T ≠ mixedSixteenPlaneIdentity) :
    ∃ (S' : GroupExtension N₁₆ P Q₅), S'.inl.range = frattini P ∧
      ∃ (x : P) (d : ZMod 2) (b c : W), S'.conjAct x = mixedSixteenFullAut d b c mixedSixteenPlaneShear := by
  obtain ⟨x, d, b, c, T, hx, hT⟩ := hproj
  have hsq := projected_action_square_one S x
  rw [hx] at hsq
  obtain ⟨U, hU⟩ := mixedSixteenLinearMap_shear_normalize T hT (plane_square_one d b c T hsq)
  let u : MulAut N₁₆ := mixedSixteenFullAut 0 0 0 U
  let S' := changeKernel u.symm S
  have hΦ' : S'.inl.range = frattini P :=
    S'.range_inl_eq_ker_rightHom.trans (S.range_inl_eq_ker_rightHom.symm.trans hΦ)
  obtain ⟨e, f, g, V, hnew⟩ := mixed_sixteen_automorphism_coordinates (S'.conjAct x)
  have he (y : W) : mixedSixteenLinearMap V (mixedSixteenLinearMap U y) =
      mixedSixteenLinearMap mixedSixteenPlaneShear (mixedSixteenLinearMap U y) := by
    have h := congrArg (fun a : N₁₆ => a.toAdd.2) (projected_changeKernel_conjAct_apply S u x (planeEmbed y))
    change (S'.conjAct x (u (planeEmbed y))).toAdd.2 = (u (S.conjAct x (planeEmbed y))).toAdd.2 at h
    simp only [hnew, hx, u, mixedSixteenFullAut_second, mixedSixteenFullAut_parity,
      planeEmbed_snd, planeEmbed_parity, zero_smul, smul_zero, add_zero] at h
    exact h.trans (hU y)
  have hV : V = mixedSixteenPlaneShear := by
    apply mixedSixteenLinearMap_injective_in_basis
    funext y
    obtain ⟨z, rfl⟩ := (mixedSixteenLinearMap_bijective U).2 y
    exact he z
  exact ⟨S', hΦ', x, e, f, g, hnew.trans (congrArg (mixedSixteenFullAut e f g) hV)⟩

/-- In the marked shear coordinates every lift action has only the four
entries of the normalized binary matrix. -/
theorem four_two_two_actions_of_shear_marking {P : Type*} [Group P]
    (S : GroupExtension N₁₆ P Q₅) (y : P) (e : ZMod 2) (f g : W)
    (hy : S.conjAct y = mixedSixteenFullAut e f g mixedSixteenPlaneShear) (x : P) :
    ∃ d b c T, S.conjAct x = mixedSixteenFullAut d b c T ∧
      b 0 = 0 ∧ c 1 = 0 ∧ (T = mixedSixteenPlaneIdentity ∨ T = mixedSixteenPlaneShear) := by
  obtain ⟨d, b, c, T, hx⟩ := mixed_sixteen_automorphism_coordinates (S.conjAct x)
  have hcomm := projected_actions_commute S x y
  rw [hx, hy] at hcomm
  have hT := mixedSixteenLinearMap_commuting_shear T
    (plane_commute d e b c f g T mixedSixteenPlaneShear hcomm)
  rcases hT with rfl | rfl
  · obtain ⟨hb, hc⟩ := mixedSixteenFullAut_commuting_shear_rows d e b c f g hcomm
    exact ⟨d, b, c, _, hx, hb, hc, Or.inl rfl⟩
  · have hsq := projected_action_square_one S x
    rw [hx] at hsq
    obtain ⟨hb, hc⟩ := mixedSixteenFullAut_shear_involution_rows d b c hsq
    exact ⟨d, b, c, _, hx, hb, hc, Or.inr rfl⟩

end Erdos1160

/-- info: 'Erdos1160.exists_four_two_two_shear_marking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_four_two_two_shear_marking

/-- info: 'Erdos1160.four_two_two_actions_of_shear_marking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.four_two_two_actions_of_shear_marking
