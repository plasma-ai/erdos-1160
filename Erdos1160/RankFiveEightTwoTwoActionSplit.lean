module

public import Erdos1160.RankFiveEightTwoTwoAutomorphisms
import Erdos1160.FrattiniElementaryFourQuotientAction
import Erdos1160.NormalizerSylowTwo
public import Erdos1160.RankFiveFourTwoTwoShearCoordinates
import Erdos1160.RankSevenFrattiniAction

/-!
# Normalized actions for the cyclic eight times cyclic two squared kernel

If the projected plane action is trivial, invariant order-four quotients
force both shifts from the cyclic coordinate to vanish. Otherwise a
marked shear restricts all actions to two transverse entries.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

local notation "N" => EightTwoTwoKernel
local notation "Q₅" => RankFiveInversionBinaryQuotient
local notation "W" => MixedSixteenPlane

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 8 × W))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 8 × W))

private def shearCyclicProbe : N := Multiplicative.ofAdd (1, 0)
private def shearPlaneProbe : N := Multiplicative.ofAdd (0, Pi.single 1 1)

private theorem shear_involution_probes :
    ∀ (d : Fin 4) (b c : W),
      eightTwoTwoFullMap d b c mixedSixteenPlaneShear
        (eightTwoTwoFullMap d b c mixedSixteenPlaneShear shearCyclicProbe) = shearCyclicProbe →
      eightTwoTwoFullMap d b c mixedSixteenPlaneShear
        (eightTwoTwoFullMap d b c mixedSixteenPlaneShear shearPlaneProbe) = shearPlaneProbe →
      b 0 = 0 ∧ c 1 = 0 := by
  decide +kernel

/-- An involution inducing the marked shear preserves the two transverse coordinates. -/
theorem eightTwoTwoFullAut_shear_involution_rows (d : Fin 4) (b c : W)
    (hsq : eightTwoTwoFullAut d b c mixedSixteenPlaneShear ^ 2 = 1) :
    b 0 = 0 ∧ c 1 = 0 := by
  rw [pow_two] at hsq
  exact shear_involution_probes d b c
    (congrArg (fun f : MulAut N => f shearCyclicProbe) hsq)
    (congrArg (fun f : MulAut N => f shearPlaneProbe) hsq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem shear_commuting_probes :
    ∀ (d e : Fin 4) (b c f g : W),
      eightTwoTwoFullMap d b c mixedSixteenPlaneIdentity
        (eightTwoTwoFullMap e f g mixedSixteenPlaneShear shearCyclicProbe) =
      eightTwoTwoFullMap e f g mixedSixteenPlaneShear
        (eightTwoTwoFullMap d b c mixedSixteenPlaneIdentity shearCyclicProbe) →
      eightTwoTwoFullMap d b c mixedSixteenPlaneIdentity
        (eightTwoTwoFullMap e f g mixedSixteenPlaneShear shearPlaneProbe) =
      eightTwoTwoFullMap e f g mixedSixteenPlaneShear
        (eightTwoTwoFullMap d b c mixedSixteenPlaneIdentity shearPlaneProbe) →
      b 0 = 0 ∧ c 1 = 0 := by
  decide +kernel

/-- An action inducing the identity on the plane and commuting with a shear
preserves the two transverse coordinates. -/
theorem eightTwoTwoFullAut_commuting_shear_rows (d e : Fin 4) (b c f g : W)
    (hcomm : Commute (eightTwoTwoFullAut d b c mixedSixteenPlaneIdentity)
      (eightTwoTwoFullAut e f g mixedSixteenPlaneShear)) :
    b 0 = 0 ∧ c 1 = 0 :=
  shear_commuting_probes d e b c f g
    (congrArg (fun f : MulAut N => f shearCyclicProbe) hcomm.eq)
    (congrArg (fun f : MulAut N => f shearPlaneProbe) hcomm.eq)

private def planeEmbed (y : W) : N := Multiplicative.ofAdd (0, y)

private theorem planeEmbed_snd (y : W) : (planeEmbed y).toAdd.2 = y := rfl

private theorem planeEmbed_parity (y : W) : eightTwoTwoParity (planeEmbed y) = 0 := by
  exact map_zero (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2))

private theorem projected_action_square_one {P : Type*} [Group P]
    (S : GroupExtension N P Q₅) (x : P) : S.conjAct x ^ 2 = 1 := by
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, ← map_pow,
    rankFiveInversionBinaryQuotient_square, map_one]

private theorem projected_actions_commute {P : Type*} [Group P]
    (S : GroupExtension N P Q₅) (x y : P) : Commute (S.conjAct x) (S.conjAct y) := by
  simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
  exact (Commute.all _ _).map S.quotientActionOfCommKernel

private theorem plane_square_one (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis)
    (hsq : eightTwoTwoFullAut d b c T ^ 2 = 1) (y : W) :
    mixedSixteenLinearMap T (mixedSixteenLinearMap T y) = y := by
  rw [pow_two] at hsq
  have h := congrArg (fun e : MulAut N => (e (planeEmbed y)).toAdd.2) hsq
  simpa only [eightTwoTwoFullAut_mul_second, planeEmbed_snd, planeEmbed_parity,
    zero_smul, add_zero, MulAut.one_apply] using h

private theorem plane_commute (d e : Fin 4) (b c f g : W) (T U : MixedSixteenTwoPlaneBasis)
    (hcomm : Commute (eightTwoTwoFullAut d b c T) (eightTwoTwoFullAut e f g U)) (y : W) :
    mixedSixteenLinearMap T (mixedSixteenLinearMap U y) =
      mixedSixteenLinearMap U (mixedSixteenLinearMap T y) := by
  have h := congrArg (fun k : MulAut N => (k (planeEmbed y)).toAdd.2) hcomm.eq
  simpa only [eightTwoTwoFullAut_mul_second, planeEmbed_snd, planeEmbed_parity,
    zero_smul, add_zero] using h

private theorem projected_changeKernel_conjAct_apply {M P Q : Type} [Group M] [Group P] [Group Q]
    (S : GroupExtension M P Q) (u : MulAut M) (x : P) (a : M) :
    (changeKernel u.symm S).conjAct x (u a) = u (S.conjAct x a) := by
  rw [conjAct_changeKernel_eq]
  change ((u⁻¹)⁻¹ * S.conjAct x * u⁻¹) (u a) = _
  rw [inv_inv]
  simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.symm_apply_apply]

/-- A nontrivially acting plane admits a marked shear after a change of
kernel coordinates. This change preserves the Frattini kernel. -/
theorem exists_eight_two_two_shear_marking {P : Type} [Group P]
    (S : GroupExtension N P Q₅) (hΦ : S.inl.range = frattini P)
    (hproj : ∃ (x : P) (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis), S.conjAct x = eightTwoTwoFullAut d b c T ∧
      T ≠ mixedSixteenPlaneIdentity) :
    ∃ (S' : GroupExtension N P Q₅), S'.inl.range = frattini P ∧
      ∃ (x : P) (d : Fin 4) (b c : W), S'.conjAct x = eightTwoTwoFullAut d b c mixedSixteenPlaneShear := by
  obtain ⟨x, d, b, c, T, hx, hT⟩ := hproj
  have hsq := projected_action_square_one S x
  rw [hx] at hsq
  obtain ⟨U, hU⟩ := mixedSixteenLinearMap_shear_normalize T hT (plane_square_one d b c T hsq)
  let u : MulAut N := eightTwoTwoFullAut 0 0 0 U
  let S' := changeKernel u.symm S
  have hΦ' : S'.inl.range = frattini P :=
    S'.range_inl_eq_ker_rightHom.trans (S.range_inl_eq_ker_rightHom.symm.trans hΦ)
  obtain ⟨e, f, g, V, hnew⟩ := eight_two_two_automorphism_coordinates (S'.conjAct x)
  have he (y : W) : mixedSixteenLinearMap V (mixedSixteenLinearMap U y) =
      mixedSixteenLinearMap mixedSixteenPlaneShear (mixedSixteenLinearMap U y) := by
    have h := congrArg (fun a : N => a.toAdd.2) (projected_changeKernel_conjAct_apply S u x (planeEmbed y))
    change (S'.conjAct x (u (planeEmbed y))).toAdd.2 = (u (S.conjAct x (planeEmbed y))).toAdd.2 at h
    simp only [hnew, hx, u, eightTwoTwoFullAut_second, eightTwoTwoFullAut_parity,
      planeEmbed_snd, planeEmbed_parity, zero_smul, smul_zero, add_zero] at h
    exact h.trans (hU y)
  have hV : V = mixedSixteenPlaneShear := by
    apply mixedSixteenLinearMap_injective_in_basis
    funext y
    obtain ⟨z, rfl⟩ := (mixedSixteenLinearMap_bijective U).2 y
    exact he z
  exact ⟨S', hΦ', x, e, f, g, hnew.trans (congrArg (eightTwoTwoFullAut e f g) hV)⟩

/-- In the marked shear coordinates every lift action has only the four
entries of the normalized binary matrix. -/
theorem eight_two_two_actions_of_shear_marking {P : Type*} [Group P]
    (S : GroupExtension N P Q₅) (y : P) (e : Fin 4) (f g : W)
    (hy : S.conjAct y = eightTwoTwoFullAut e f g mixedSixteenPlaneShear) (x : P) :
    ∃ d b c T, S.conjAct x = eightTwoTwoFullAut d b c T ∧
      b 0 = 0 ∧ c 1 = 0 ∧ (T = mixedSixteenPlaneIdentity ∨ T = mixedSixteenPlaneShear) := by
  obtain ⟨d, b, c, T, hx⟩ := eight_two_two_automorphism_coordinates (S.conjAct x)
  have hcomm := projected_actions_commute S x y
  rw [hx, hy] at hcomm
  have hT := mixedSixteenLinearMap_commuting_shear T
    (plane_commute d e b c f g T mixedSixteenPlaneShear hcomm)
  rcases hT with rfl | rfl
  · obtain ⟨hb, hc⟩ := eightTwoTwoFullAut_commuting_shear_rows d e b c f g hcomm
    exact ⟨d, b, c, _, hx, hb, hc, Or.inl rfl⟩
  · have hsq := projected_action_square_one S x
    rw [hx] at hsq
    obtain ⟨hb, hc⟩ := eightTwoTwoFullAut_shear_involution_rows d b c hsq
    exact ⟨d, b, c, _, hx, hb, hc, Or.inr rfl⟩


private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private local instance : Fintype Klein := inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
private local instance : DecidableEq Klein := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

private def parityAndPlane (i : Fin 2) : N →* Klein :=
  AddMonoidHom.toMultiplicative
    { toFun := fun z => (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) z.1, z.2 i)
      map_zero' := by simp
      map_add' := by intro a b; simp [map_add] }

private theorem parityAndPlane_surjective (i : Fin 2) :
    Function.Surjective (parityAndPlane i) := by
  intro a
  refine ⟨Multiplicative.ofAdd ((a.toAdd.1.val : ZMod 8), Pi.single i a.toAdd.2), ?_⟩
  apply Multiplicative.toAdd.injective
  apply Prod.ext
  · exact (by decide +kernel : ∀ x : ZMod 2,
      ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (x.val : ZMod 8) = x) a.toAdd.1
  · exact Pi.single_eq_same _ _

private theorem eight_two_two_zero_shift_of_trivial_plane {P : Type} [Group P] [Finite P]
    (S : GroupExtension N P Q₅) (hp : IsPGroup 2 P) (hΦ : S.inl.range = frattini P)
    (d : P → Fin 4) (b c : P → W)
    (hact : ∀ x, S.conjAct x = eightTwoTwoFullAut (d x) (b x) (c x) mixedSixteenPlaneIdentity)
    (x : P) : c x = 0 := by
  funext i
  have hstable (y : P) (z : N) (hz : parityAndPlane i z = 1) :
      parityAndPlane i (S.conjAct y z) = 1 := by
    have hpz : eightTwoTwoParity z = 0 := congrArg (fun v : Klein => v.toAdd.1) hz
    have hiz : z.toAdd.2 i = 0 := congrArg (fun v : Klein => v.toAdd.2) hz
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · change eightTwoTwoParity (S.conjAct y z) = 0
      rw [hact, eightTwoTwoFullAut_parity, hpz]
    · change (S.conjAct y z).toAdd.2 i = 0
      rw [hact, eightTwoTwoFullAut_second, mixedSixteenLinearMap_identity, hpz, zero_smul, add_zero, hiz]
  have hf := frattini_extension_fixes_elementary_four_quotient S hp hΦ (parityAndPlane i)
    (parityAndPlane_surjective i) (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by decide +kernel) hstable x shearCyclicProbe
  have h := congrArg (fun v : Klein => v.toAdd.2) hf
  change (S.conjAct x shearCyclicProbe).toAdd.2 i = shearCyclicProbe.toAdd.2 i at h
  rw [hact, eightTwoTwoFullAut_second, mixedSixteenLinearMap_identity,
    show eightTwoTwoParity shearCyclicProbe = 1 by decide +kernel, one_smul] at h
  change ((0 : W) + c x) i = (0 : W) i at h
  rwa [zero_add] at h

/-- Both normalized action families for the noncentral mixed Frattini kernel. -/
def RankFiveEightTwoTwoNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty (frattini P ≃* N) ∧ ¬ frattini P ≤ center P

/-- An extension with the mixed Frattini kernel admits either a top-row
action or an action in marked shear coordinates. -/
theorem rankFiveEightTwoTwo_extension_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (h : RankFiveEightTwoTwoNoncentralFrattini P) :
    ∃ S : GroupExtension N P Q₅, S.inl.range = frattini P ∧
      ((∀ x : P, ∃ (d : Fin 4) (b : W),
        S.conjAct x = eightTwoTwoFullAut d b 0 mixedSixteenPlaneIdentity) ∨
        (∀ x : P, ∃ (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis),
          S.conjAct x = eightTwoTwoFullAut d b c T ∧ b 0 = 0 ∧ c 1 = 0 ∧
            (T = mixedSixteenPlaneIdentity ∨ T = mixedSixteenPlaneShear)) ∧
        (∃ (x : P) (d : Fin 4) (b c : W),
          S.conjAct x = eightTwoTwoFullAut d b c mixedSixteenPlaneShear)) := by
  classical
  obtain ⟨hrank, ⟨u⟩, _⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* Q₅ := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hrank]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  choose d b c T hact using fun x : P => eight_two_two_automorphism_coordinates (S.conjAct x)
  by_cases he : ∃ x : P, T x ≠ mixedSixteenPlaneIdentity
  · obtain ⟨x, hx⟩ := he
    obtain ⟨U, hU, y, a, f, g, hy⟩ := exists_eight_two_two_shear_marking S hΦ
      ⟨x, d x, b x, c x, T x, hact x, hx⟩
    exact ⟨U, hU, Or.inr ⟨eight_two_two_actions_of_shear_marking U y a f g hy,
      y, a, f, g, hy⟩⟩
  · have hT (x : P) : T x = mixedSixteenPlaneIdentity := not_ne_iff.mp (fun hx => he ⟨x, hx⟩)
    have htop (x : P) := (hact x).trans (congrArg (eightTwoTwoFullAut (d x) (b x) (c x)) (hT x))
    have hshift := eight_two_two_zero_shift_of_trivial_plane S hp hΦ d b c htop
    exact ⟨S, hΦ, Or.inl fun x => ⟨d x, b x, by rw [htop, hshift]⟩⟩

end Erdos1160

/-- info: 'Erdos1160.rankFiveEightTwoTwo_extension_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFiveEightTwoTwo_extension_cover
