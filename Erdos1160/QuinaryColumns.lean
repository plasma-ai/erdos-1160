module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Basis changes on the plane over the field with five elements

A pair of columns with nonzero determinant gives a group automorphism of
the elementary abelian group of order twenty-five.
-/

@[expose] public section

namespace Erdos1160

abbrev QuinaryPlane := ZMod 5 × ZMod 5

abbrev QuinaryColumns := QuinaryPlane × QuinaryPlane

/-- The determinant of a pair of column vectors. -/
def quinaryColumnsDet (s : QuinaryColumns) : ZMod 5 :=
  s.1.1 * s.2.2 - s.2.1 * s.1.2

private def quinaryColumnsAddHom (s : QuinaryColumns) : QuinaryPlane →+ QuinaryPlane where
  toFun x := x.1 • s.1 + x.2 • s.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul, add_add_add_comm]

private theorem quinaryColumnsAddHom_injective (s : QuinaryColumns) (hs : quinaryColumnsDet s ≠ 0) :
    Function.Injective (quinaryColumnsAddHom s) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hzero (x : QuinaryPlane) (hx : quinaryColumnsAddHom s x = 0) : x = 0 := by
    have h₁ : x.1 * s.1.1 + x.2 * s.2.1 = 0 := congrArg Prod.fst hx
    have h₂ : x.1 * s.1.2 + x.2 * s.2.2 = 0 := congrArg Prod.snd hx
    have hx₁ : quinaryColumnsDet s * x.1 = 0 := by
      calc
        _ = s.2.2 * (x.1 * s.1.1 + x.2 * s.2.1) -
            s.2.1 * (x.1 * s.1.2 + x.2 * s.2.2) := by unfold quinaryColumnsDet; ring
        _ = 0 := by rw [h₁, h₂]; simp
    have hx₂ : quinaryColumnsDet s * x.2 = 0 := by
      calc
        _ = s.1.1 * (x.1 * s.1.2 + x.2 * s.2.2) -
            s.1.2 * (x.1 * s.1.1 + x.2 * s.2.1) := by unfold quinaryColumnsDet; ring
        _ = 0 := by rw [h₁, h₂]; simp
    exact Prod.ext ((mul_eq_zero.mp hx₁).resolve_left hs) ((mul_eq_zero.mp hx₂).resolve_left hs)
  intro x y h
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, h, sub_self]

/-- The automorphism that sends the standard basis to the two specified columns. -/
@[no_expose] noncomputable def quinaryColumnsMulAut (s : QuinaryColumns) (hs : quinaryColumnsDet s ≠ 0) :
    MulAut (Multiplicative QuinaryPlane) :=
  let f := quinaryColumnsAddHom s
  let hf := quinaryColumnsAddHom_injective s hs
  (AddEquiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩).toMultiplicative

theorem quinaryColumnsMulAut_apply (s : QuinaryColumns) (hs : quinaryColumnsDet s ≠ 0)
    (x : QuinaryPlane) :
    (quinaryColumnsMulAut s hs (Multiplicative.ofAdd x)).toAdd = x.1 • s.1 + x.2 • s.2 := by
  rfl

end Erdos1160
