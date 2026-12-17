module

public import Erdos1160.RankFiveFourTwoTwoAutomorphisms

/-!
# Shear coordinates for the action on the elementary summand

In two binary dimensions every nonidentity involution can be put in the
same shear form. Squares and commutations with that shear restrict the
other two coordinate rows.
-/

@[expose] public section

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "W" => MixedSixteenPlane

local instance fourTwoTwoShearFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × W))
local instance fourTwoTwoShearDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × W))

local instance fourTwoTwoShearBasisDecidableEq : DecidableEq MixedSixteenTwoPlaneBasis :=
  inferInstanceAs (DecidableEq {t : W × W // t.1 ≠ 0 ∧ t.2 ≠ 0 ∧ t.1 ≠ t.2})

/-- The elementary shear adding coordinate one to coordinate zero. -/
def mixedSixteenPlaneShear : MixedSixteenTwoPlaneBasis :=
  ⟨(Pi.single 0 1, 1), by decide +kernel⟩

theorem mixedSixteenPlaneShear_ne_identity : mixedSixteenPlaneShear ≠ mixedSixteenPlaneIdentity := by
  decide +kernel

theorem mixedSixteenLinearMap_shear_apply_zero (y : W) :
    mixedSixteenLinearMap mixedSixteenPlaneShear y 0 = y 0 + y 1 :=
  (by decide +kernel : ∀ z : W, mixedSixteenLinearMap mixedSixteenPlaneShear z 0 = z 0 + z 1) y

theorem mixedSixteenLinearMap_shear_apply_one (y : W) :
    mixedSixteenLinearMap mixedSixteenPlaneShear y 1 = y 1 :=
  (by decide +kernel : ∀ z : W, mixedSixteenLinearMap mixedSixteenPlaneShear z 1 = z 1) y

private def normalizedShearChange (T : MixedSixteenTwoPlaneBasis) : MixedSixteenTwoPlaneBasis :=
  if mixedSixteenLinearMap T (Pi.single 0 1) = Pi.single 0 1 then mixedSixteenPlaneIdentity
  else if mixedSixteenLinearMap T (Pi.single 1 1) = Pi.single 1 1 then
    ⟨(Pi.single 1 1, Pi.single 0 1), by decide +kernel⟩
  else ⟨(1, Pi.single 1 1), by decide +kernel⟩

/-- Every nonidentity involution of the elementary plane is conjugate to the marked shear. -/
theorem mixedSixteenLinearMap_shear_normalize (T : MixedSixteenTwoPlaneBasis)
    (hne : T ≠ mixedSixteenPlaneIdentity)
    (hsq : ∀ y : W, mixedSixteenLinearMap T (mixedSixteenLinearMap T y) = y) :
    ∃ U : MixedSixteenTwoPlaneBasis, ∀ y : W,
      mixedSixteenLinearMap U (mixedSixteenLinearMap T y) =
        mixedSixteenLinearMap mixedSixteenPlaneShear (mixedSixteenLinearMap U y) :=
  ⟨normalizedShearChange T,
    (by decide +kernel : ∀ A : MixedSixteenTwoPlaneBasis, A ≠ mixedSixteenPlaneIdentity →
      (∀ y : W, mixedSixteenLinearMap A (mixedSixteenLinearMap A y) = y) →
      ∀ y : W, mixedSixteenLinearMap (normalizedShearChange A) (mixedSixteenLinearMap A y) =
        mixedSixteenLinearMap mixedSixteenPlaneShear (mixedSixteenLinearMap (normalizedShearChange A) y))
      T hne hsq⟩

/-- The centralizer of the marked shear on the elementary plane has order two. -/
theorem mixedSixteenLinearMap_commuting_shear (T : MixedSixteenTwoPlaneBasis)
    (hcomm : ∀ y : W, mixedSixteenLinearMap T (mixedSixteenLinearMap mixedSixteenPlaneShear y) =
      mixedSixteenLinearMap mixedSixteenPlaneShear (mixedSixteenLinearMap T y)) :
    T = mixedSixteenPlaneIdentity ∨ T = mixedSixteenPlaneShear :=
  (by decide +kernel : ∀ A : MixedSixteenTwoPlaneBasis,
    (∀ y : W, mixedSixteenLinearMap A (mixedSixteenLinearMap mixedSixteenPlaneShear y) =
      mixedSixteenLinearMap mixedSixteenPlaneShear (mixedSixteenLinearMap A y)) →
    A = mixedSixteenPlaneIdentity ∨ A = mixedSixteenPlaneShear) T hcomm

private def shearCyclicProbe : N₁₆ := Multiplicative.ofAdd (1, 0)
private def shearPlaneProbe : N₁₆ := Multiplicative.ofAdd (0, Pi.single 1 1)

private theorem shear_involution_probes :
    ∀ (d : ZMod 2) (b c : W),
      mixedSixteenFullMap d b c mixedSixteenPlaneShear
        (mixedSixteenFullMap d b c mixedSixteenPlaneShear shearCyclicProbe) = shearCyclicProbe →
      mixedSixteenFullMap d b c mixedSixteenPlaneShear
        (mixedSixteenFullMap d b c mixedSixteenPlaneShear shearPlaneProbe) = shearPlaneProbe →
      b 0 = 0 ∧ c 1 = 0 := by
  decide +kernel

/-- An involution inducing the marked shear preserves the two transverse coordinates. -/
theorem mixedSixteenFullAut_shear_involution_rows (d : ZMod 2) (b c : W)
    (hsq : mixedSixteenFullAut d b c mixedSixteenPlaneShear ^ 2 = 1) :
    b 0 = 0 ∧ c 1 = 0 := by
  rw [pow_two] at hsq
  exact shear_involution_probes d b c
    (congrArg (fun f : MulAut N₁₆ => f shearCyclicProbe) hsq)
    (congrArg (fun f : MulAut N₁₆ => f shearPlaneProbe) hsq)

private theorem shear_commuting_probes :
    ∀ (d e : ZMod 2) (b c f g : W),
      mixedSixteenFullMap d b c mixedSixteenPlaneIdentity
        (mixedSixteenFullMap e f g mixedSixteenPlaneShear shearCyclicProbe) =
      mixedSixteenFullMap e f g mixedSixteenPlaneShear
        (mixedSixteenFullMap d b c mixedSixteenPlaneIdentity shearCyclicProbe) →
      mixedSixteenFullMap d b c mixedSixteenPlaneIdentity
        (mixedSixteenFullMap e f g mixedSixteenPlaneShear shearPlaneProbe) =
      mixedSixteenFullMap e f g mixedSixteenPlaneShear
        (mixedSixteenFullMap d b c mixedSixteenPlaneIdentity shearPlaneProbe) →
      b 0 = 0 ∧ c 1 = 0 := by
  decide +kernel

/-- An action inducing the identity on the plane and commuting with a shear
preserves the two transverse coordinates. -/
theorem mixedSixteenFullAut_commuting_shear_rows (d e : ZMod 2) (b c f g : W)
    (hcomm : Commute (mixedSixteenFullAut d b c mixedSixteenPlaneIdentity)
      (mixedSixteenFullAut e f g mixedSixteenPlaneShear)) :
    b 0 = 0 ∧ c 1 = 0 :=
  shear_commuting_probes d e b c f g
    (congrArg (fun f : MulAut N₁₆ => f shearCyclicProbe) hcomm.eq)
    (congrArg (fun f : MulAut N₁₆ => f shearPlaneProbe) hcomm.eq)

end Erdos1160

/-- info: 'Erdos1160.mixedSixteenFullAut_commuting_shear_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedSixteenFullAut_commuting_shear_rows
