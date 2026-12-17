module

public import Erdos1160.RankFiveEightTwoTwoActionSplit
public import Erdos1160.RankFiveFourTwoTwoShearCoordinates
import Mathlib.Data.Fin.Init
import Mathlib.Tactic.FinCases

/-!
# Binary labels for the two marked order-thirty-two actions
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

local notation "N" => EightTwoTwoKernel
local notation "W" => MixedSixteenPlane

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 8 × W))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 8 × W))

def eightTwoTwoActionDigit (n i : ℕ) : ZMod 2 := if n.testBit i then 1 else 0

def eightTwoTwoCodeTopRow (i : Fin 16) (j : Fin 2) : ZMod 2 := eightTwoTwoActionDigit i.val (2 + j.val)
def eightTwoTwoCodeShearRow (i : Fin 32) : W := Pi.single 1 (eightTwoTwoActionDigit i.val 2)
def eightTwoTwoCodeShearShift (i : Fin 32) : W := Pi.single 0 (eightTwoTwoActionDigit i.val 3)
def eightTwoTwoCodeShearPlane (i : Fin 32) : MixedSixteenTwoPlaneBasis :=
  if i.val.testBit 4 then mixedSixteenPlaneShear else mixedSixteenPlaneIdentity

/-- The packed action with trivial plane projection. -/
def eightTwoTwoTopMap (i : Fin 16) : N → N :=
  eightTwoTwoFullMap (Fin.ofNat 4 i.val) (eightTwoTwoCodeTopRow i) 0 mixedSixteenPlaneIdentity

/-- The packed action with plane projection in the marked shear subgroup. -/
def eightTwoTwoShearMap (i : Fin 32) : N → N :=
  eightTwoTwoFullMap (Fin.ofNat 4 i.val) (eightTwoTwoCodeShearRow i) (eightTwoTwoCodeShearShift i) (eightTwoTwoCodeShearPlane i)

/-- The top-row action as a group automorphism. -/
noncomputable def eightTwoTwoTopAut (i : Fin 16) : MulAut N :=
  eightTwoTwoFullAut (Fin.ofNat 4 i.val) (eightTwoTwoCodeTopRow i) 0 mixedSixteenPlaneIdentity

/-- The marked shear action as a group automorphism. -/
noncomputable def eightTwoTwoShearAut (i : Fin 32) : MulAut N :=
  eightTwoTwoFullAut (Fin.ofNat 4 i.val) (eightTwoTwoCodeShearRow i) (eightTwoTwoCodeShearShift i) (eightTwoTwoCodeShearPlane i)

theorem eightTwoTwoTopAut_apply (i : Fin 16) (a : N) :
    eightTwoTwoTopAut i a = eightTwoTwoTopMap i a := rfl

theorem eightTwoTwoShearAut_apply (i : Fin 32) (a : N) :
    eightTwoTwoShearAut i a = eightTwoTwoShearMap i a := rfl

theorem eightTwoTwoTopAut_zero : eightTwoTwoTopAut 0 = 1 :=
  MulEquiv.ext (by decide +kernel : ∀ z : N, eightTwoTwoTopMap 0 z = z)

theorem eightTwoTwoShearAut_zero : eightTwoTwoShearAut 0 = 1 :=
  MulEquiv.ext (by decide +kernel : ∀ z : N, eightTwoTwoShearMap 0 z = z)

private def actionProbes (f : N → N) : N × N × N :=
  (f (Multiplicative.ofAdd (1, 0)),
    f (Multiplicative.ofAdd (0, Pi.single 0 1)),
    f (Multiplicative.ofAdd (0, Pi.single 1 1)))

private theorem actionProbes_injective :
    Function.Injective (fun α : MulAut N => actionProbes α) := by
  intro α β h
  exact eightTwoTwoAut_ext α β
    (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem topMap_xor : ∀ (i j : Fin 16),
    actionProbes (eightTwoTwoTopMap (i ^^^ j)) =
      actionProbes (eightTwoTwoTopMap i ∘ eightTwoTwoTopMap j) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem shearMap_xor : ∀ (i j : Fin 32),
    actionProbes (eightTwoTwoShearMap (i ^^^ j)) =
      actionProbes (eightTwoTwoShearMap i ∘ eightTwoTwoShearMap j) := by
  intro i
  fin_cases i <;> decide +kernel

theorem eightTwoTwoTopAut_xor (i j : Fin 16) :
    eightTwoTwoTopAut (i ^^^ j) = eightTwoTwoTopAut i * eightTwoTwoTopAut j :=
  actionProbes_injective (topMap_xor i j)

theorem eightTwoTwoShearAut_xor (i j : Fin 32) :
    eightTwoTwoShearAut (i ^^^ j) = eightTwoTwoShearAut i * eightTwoTwoShearAut j :=
  actionProbes_injective (shearMap_xor i j)

theorem eightTwoTwoTopAut_injective : Function.Injective eightTwoTwoTopAut := by
  intro i j h
  exact (by decide +kernel : ∀ a b : Fin 16,
    actionProbes (eightTwoTwoTopMap a) = actionProbes (eightTwoTwoTopMap b) → a = b)
    i j (congrArg (fun α : MulAut N => actionProbes α) h)

set_option maxHeartbeats 4000000 in
theorem eightTwoTwoShearAut_injective : Function.Injective eightTwoTwoShearAut := by
  intro i j h
  exact (by decide +kernel : ∀ a b : Fin 32,
    actionProbes (eightTwoTwoShearMap a) = actionProbes (eightTwoTwoShearMap b) → a = b)
    i j (congrArg (fun α : MulAut N => actionProbes α) h)

private def topCode (d : Fin 4) (b : W) : Fin 16 :=
  Fin.ofNat 16 (d.val + 4 * (b 0).val + 8 * (b 1).val)

theorem exists_eightTwoTwoTopAut (d : Fin 4) (b : W) :
    ∃ i : Fin 16, eightTwoTwoTopAut i = eightTwoTwoFullAut d b 0 mixedSixteenPlaneIdentity :=
  ⟨topCode d b, MulEquiv.ext ((by decide +kernel : ∀ (a : Fin 4) (r : W) (z : N),
    eightTwoTwoTopMap (topCode a r) z = eightTwoTwoFullMap a r 0 mixedSixteenPlaneIdentity z) d b)⟩

private def shearCode (d : Fin 4) (b c : W) (s : Bool) : Fin 32 :=
  Fin.ofNat 32 (d.val + 4 * (b 1).val + 8 * (c 0).val + if s then 16 else 0)

private theorem shearCodeMap :
    ∀ (d : Fin 4) (b c : W) (s : Bool) (z : N), b 0 = 0 → c 1 = 0 →
      eightTwoTwoShearMap (shearCode d b c s) z = eightTwoTwoFullMap d b c
        (if s then mixedSixteenPlaneShear else mixedSixteenPlaneIdentity) z := by
  intro d
  fin_cases d <;> decide +kernel

theorem exists_eightTwoTwoShearAut (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis)
    (hb : b 0 = 0) (hc : c 1 = 0)
    (hT : T = mixedSixteenPlaneIdentity ∨ T = mixedSixteenPlaneShear) :
    ∃ i : Fin 32, eightTwoTwoShearAut i = eightTwoTwoFullAut d b c T ∧
      (T = mixedSixteenPlaneShear → i.val.testBit 4 = true) := by
  rcases hT with rfl | rfl
  · refine ⟨shearCode d b c false, MulEquiv.ext fun z => shearCodeMap d b c false z hb hc, ?_⟩
    exact fun h => (mixedSixteenPlaneShear_ne_identity h.symm).elim
  · refine ⟨shearCode d b c true, MulEquiv.ext fun z => shearCodeMap d b c true z hb hc, fun _ => ?_⟩
    exact (by decide +kernel : ∀ (a : Fin 4) (r t : W),
      (shearCode a r t true).val.testBit 4 = true) d b c

end Erdos1160
