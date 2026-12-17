module

public import Erdos1160.RankFiveFourTwoTwoProjectedSurjectivity
public import Erdos1160.RankFiveFourTwoTwoShearCoordinates
import Mathlib.Data.Fin.Init

/-!
# Binary action codes for the normalized mixed kernel

The four bits specify the two top-row coefficients, the line shift, and
the shear on the elementary plane. Composition adds the codes by XOR.
-/

@[expose] public section

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "W" => MixedSixteenPlane

local instance fourTwoTwoNormalizedFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × W))
local instance fourTwoTwoNormalizedDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × W))

/-- The row from the elementary plane to the doubled cyclic coordinate. -/
def mixedNormalizedActionRow (i : Fin 16) : W := Pi.single 1 (mixedNormalizedActionBit i.val 1)

/-- The parity shift into the common elementary line. -/
def mixedNormalizedActionShift (i : Fin 16) : W := Pi.single 0 (mixedNormalizedActionBit i.val 2)

/-- The plane action specified by the high code bit. -/
def mixedNormalizedActionPlane (i : Fin 16) : MixedSixteenTwoPlaneBasis :=
  if i.val.testBit 3 then mixedSixteenPlaneShear else mixedSixteenPlaneIdentity

/-- The computable formula for the normalized action. -/
def mixedNormalizedMap (i : Fin 16) : N₁₆ → N₁₆ :=
  mixedSixteenFullMap (mixedNormalizedActionBit i.val 0) (mixedNormalizedActionRow i)
    (mixedNormalizedActionShift i) (mixedNormalizedActionPlane i)

/-- The automorphism specified by the binary action code. -/
noncomputable def mixedNormalizedAut (i : Fin 16) : MulAut N₁₆ :=
  mixedSixteenFullAut (mixedNormalizedActionBit i.val 0) (mixedNormalizedActionRow i)
    (mixedNormalizedActionShift i) (mixedNormalizedActionPlane i)

theorem mixedNormalizedAut_apply (i : Fin 16) (a : N₁₆) :
    mixedNormalizedAut i a = mixedNormalizedMap i a :=
  rfl

@[simp] theorem mixedNormalizedAut_zero : mixedNormalizedAut 0 = 1 := by
  apply MulEquiv.ext
  intro a
  exact (by decide +kernel : ∀ z : N₁₆, mixedNormalizedMap 0 z = z) a

theorem mixedNormalizedAut_xor (i j : Fin 16) :
    mixedNormalizedAut (i ^^^ j) = mixedNormalizedAut i * mixedNormalizedAut j := by
  apply MulEquiv.ext
  intro a
  exact (by decide +kernel : ∀ (k l : Fin 16) (z : N₁₆),
    mixedNormalizedMap (k ^^^ l) z = mixedNormalizedMap k (mixedNormalizedMap l z)) i j a

private def normalizedCyclicProbe : N₁₆ := Multiplicative.ofAdd (1, 0)
private def normalizedPlaneProbe : N₁₆ := Multiplicative.ofAdd (0, Pi.single 1 1)

theorem mixedNormalizedAut_injective : Function.Injective mixedNormalizedAut := by
  intro i j h
  exact (by decide +kernel : ∀ k l : Fin 16,
    (mixedNormalizedMap k normalizedCyclicProbe, mixedNormalizedMap k normalizedPlaneProbe) =
      (mixedNormalizedMap l normalizedCyclicProbe, mixedNormalizedMap l normalizedPlaneProbe) →
        k = l) i j
    (congrArg (fun a : MulAut N₁₆ => (a normalizedCyclicProbe, a normalizedPlaneProbe)) h)

theorem mixedNormalizedAut_line (i : Fin 16) (a : N₁₆) :
    mixedNormalizedLine (mixedNormalizedAut i a) =
      mixedNormalizedLine a + mixedNormalizedRead (mixedNormalizedActionBottom i) a :=
  (by decide +kernel : ∀ (j : Fin 16) (b : N₁₆),
    mixedNormalizedLine (mixedNormalizedMap j b) =
      mixedNormalizedLine b + mixedNormalizedRead (mixedNormalizedActionBottom j) b) i a

theorem mixedNormalizedAut_parity (i : Fin 16) (a : N₁₆) :
    inversionSixteenParity (mixedNormalizedAut i a) = inversionSixteenParity a :=
  mixedSixteenFullAut_parity _ _ _ _ a

theorem mixedNormalizedAut_other (i : Fin 16) (a : N₁₆) :
    mixedNormalizedOther (mixedNormalizedAut i a) = mixedNormalizedOther a :=
  (by decide +kernel : ∀ (j : Fin 16) (b : N₁₆),
    mixedNormalizedOther (mixedNormalizedMap j b) = mixedNormalizedOther b) i a

private def normalizedActionIndex (d : ZMod 2) (b c : W) (s : Bool) : Fin 16 :=
  Fin.ofNat 16 (d.val + 2 * (b 1).val + 4 * (c 0).val + if s then 8 else 0)

private theorem normalizedActionIndex_correct :
    ∀ (d : ZMod 2) (b c : W) (s : Bool), b 0 = 0 → c 1 = 0 → ∀ a : N₁₆,
      mixedSixteenFullMap d b c (if s then mixedSixteenPlaneShear else mixedSixteenPlaneIdentity) a =
        mixedNormalizedMap (normalizedActionIndex d b c s) a := by
  decide +kernel

private theorem normalizedActionIndex_shear_bottom :
    ∀ (d : ZMod 2) (b c : W), mixedNormalizedActionBottom (normalizedActionIndex d b c true) ≠ 0 := by
  decide +kernel

/-- The codes cover all actions with one of the two marked plane actions and
zero transverse row and shift. An action with a shear has nonzero bottom code. -/
theorem mixedNormalizedAut_of_fullAut (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis)
    (hb : b 0 = 0) (hc : c 1 = 0)
    (hT : T = mixedSixteenPlaneIdentity ∨ T = mixedSixteenPlaneShear) :
    ∃ i : Fin 16, mixedSixteenFullAut d b c T = mixedNormalizedAut i ∧
      (T = mixedSixteenPlaneShear → mixedNormalizedActionBottom i ≠ 0) := by
  rcases hT with rfl | rfl
  · exact ⟨normalizedActionIndex d b c false,
      MulEquiv.ext (normalizedActionIndex_correct d b c false hb hc),
      fun h => (mixedSixteenPlaneShear_ne_identity h.symm).elim⟩
  · exact ⟨normalizedActionIndex d b c true,
      MulEquiv.ext (normalizedActionIndex_correct d b c true hb hc),
      fun _ => normalizedActionIndex_shear_bottom d b c⟩

end Erdos1160

/-- info: 'Erdos1160.mixedNormalizedAut_of_fullAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedNormalizedAut_of_fullAut
