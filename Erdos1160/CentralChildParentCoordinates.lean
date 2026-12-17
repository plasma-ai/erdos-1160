module

public import Erdos1160.CentralTwoGeneratorColumns
public import Erdos1160.CentralTwoForwardCover
public import Erdos1160.MarkedRelationLayerCocycles
import all Erdos1160.CentralTwoGeneratorColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parent coordinates for a central cocycle on an index-two child
-/

@[expose] public section

namespace Erdos1160
namespace CentralChild

variable {Q I : Type} [Group Q] [Finite Q] {c : Q → Q → ZMod 2} (hc : IsCentralTwoCocycle c)

abbrev Model := centralTwoModel c hc

def point (a : Q) (i : ZMod 2) : Model hc := (a, i)
def base (a : Q) : Model hc := point hc a 0
def kernel : Model hc := point hc 1 1

private theorem base_one : base hc 1 = 1 := rfl

private theorem kernel_mul_point (a : Q) (i : ZMod 2) :
    kernel hc * point hc a i = point hc a (1 + i) := by
  change (1 * a, 1 + i + c 1 a) = _
  rw [one_mul, hc.2.1, add_zero]
  rfl

private theorem point_mul_kernel (a : Q) (i : ZMod 2) :
    point hc a i * kernel hc = point hc a (1 + i) := by
  change (a * 1, i + 1 + c a 1) = _
  rw [mul_one, hc.2.2, add_zero, add_comm]
  rfl

private theorem kernel_square : kernel hc * kernel hc = 1 := by
  rw [show kernel hc * kernel hc = point hc 1 (1 + 1) from kernel_mul_point hc 1 1]
  rfl

/-- The gauge chooses word lifts for the old generators and one of the two lifts of the kernel. -/
def parentGauge (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2)
    (t : ZMod 2) (x : Model hc) : ZMod 2 :=
  w.columnEval (fun a i => f (base hc a) (base hc (w.generator i))) 1 x.1 +
    x.2 * (f (kernel hc) (base hc x.1) + t)

def parentFactor (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2)
    (t : ZMod 2) (x y : Model hc) : ZMod 2 :=
  f x y + parentGauge hc w f t x + parentGauge hc w f t y + parentGauge hc w f t (x * y)

theorem parentGauge_one (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2) (t : ZMod 2) :
    parentGauge hc w f t 1 = 0 := by
  change w.columnEval _ 1 1 + 0 * _ = 0
  simp

theorem parentGauge_generator (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2)
    (hf : IsCentralTwoCocycle f) (t : ZMod 2) (i : I) : parentGauge hc w f t (base hc (w.generator i)) = 0 := by
  change w.columnEval (fun a j => f (base hc a) (base hc (w.generator j))) 1 (w.generator i) + 0 * _ = 0
  rw [zero_mul, add_zero, w.columnEval_generator, base_one]
  exact hf.2.1 _

theorem parentGauge_kernel (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2)
    (hf : IsCentralTwoCocycle f) (t : ZMod 2) : parentGauge hc w f t (kernel hc) = t := by
  change w.columnEval _ 1 1 + 1 * (f _ (base hc 1) + t) = t
  rw [w.columnEval_one, base_one, hf.2.2, zero_add, one_mul, zero_add]

theorem parentFactor_cocycle (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2)
    (hf : IsCentralTwoCocycle f) (t : ZMod 2) : IsCentralTwoCocycle (parentFactor hc w f t) := by
  exact CentralTwoGeneratorWords.normalizedByGauge_isCocycle (MulEquiv.refl _) hf
    (parentGauge hc w f t) (parentGauge_one hc w f t)

private theorem gauge_point (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2)
    (t : ZMod 2) (a : Q) (i : ZMod 2) : parentGauge hc w f t (point hc a i) =
    w.columnEval (fun u k => f (base hc u) (base hc (w.generator k))) 1 a + i * (f (kernel hc) (base hc a) + t) := rfl

theorem parentFactor_kernel_base (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2)
    (hf : IsCentralTwoCocycle f) (t : ZMod 2) (a : Q) : parentFactor hc w f t (kernel hc) (base hc a) = 0 := by
  rw [parentFactor, parentGauge_kernel hc w f hf t, show kernel hc * base hc a = point hc a 1 by
    simpa only [base, add_zero] using kernel_mul_point hc a 0]
  simp only [show base hc a = point hc a 0 from rfl, gauge_point, one_mul, zero_mul, add_zero]
  exact (show _ = (f (kernel hc) (point hc a 0) + t + w.columnEval (fun u k => f (base hc u) (base hc (w.generator k))) 1 a) +
      (f (kernel hc) (point hc a 0) + t + w.columnEval (fun u k => f (base hc u) (base hc (w.generator k))) 1 a) from by ac_rfl).trans (CharTwo.add_self_eq_zero _)

theorem parentFactor_tree (w : CentralTwoGeneratorWords Q I) (hn : w.ColumnsNormalized c)
    (f : Model hc → Model hc → ZMod 2) (hf : IsCentralTwoCocycle f) (t : ZMod 2) :
    w.ColumnsNormalized (fun a b => parentFactor hc w f t (base hc a) (base hc b)) := by
  intro a i hi
  have hprod : base hc a * base hc (w.generator i) = base hc (a * w.generator i) := by
    change (a * w.generator i, 0 + 0 + c a (w.generator i)) = (a * w.generator i, 0)
    rw [hn a i hi]
    rfl
  change parentFactor hc w f t (base hc a) (base hc (w.generator i)) = 0
  rw [parentFactor, hprod, parentGauge_generator hc w f hf t]
  rw [show base hc a = point hc a 0 from rfl, show base hc (a * w.generator i) = point hc (a * w.generator i) 0 from rfl]
  simp only [gauge_point, zero_mul, add_zero, w.columnEval_step _ _ _ _ hi, one_mul]
  exact (show _ = (f (base hc a) (base hc (w.generator i)) + w.columnEval (fun u k => f (base hc u) (base hc (w.generator k))) 1 a) +
      (f (base hc a) (base hc (w.generator i)) + w.columnEval (fun u k => f (base hc u) (base hc (w.generator k))) 1 a) from by ac_rfl).trans (CharTwo.add_self_eq_zero _)

end CentralChild
end Erdos1160
