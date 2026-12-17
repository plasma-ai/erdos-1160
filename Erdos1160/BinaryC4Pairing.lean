module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Binary alternating forms from commutator pairings with values in a cyclic group of order four
-/

@[expose] public section

namespace Erdos1160

open LinearMap (BilinForm)

/-- The binary bit of an element of the order-two subgroup in a cyclic group of order four. -/
def c4EvenBit (z : Multiplicative (ZMod 4)) : ZMod 2 :=
  if Multiplicative.toAdd z = 2 then 1 else 0

theorem c4EvenBit_mul : ∀ a b : Multiplicative (ZMod 4), a ^ 2 = 1 → b ^ 2 = 1 →
    c4EvenBit (a * b) = c4EvenBit a + c4EvenBit b := by
  let : Fintype (Multiplicative (ZMod 4)) := inferInstanceAs (Fintype (ZMod 4))
  decide

theorem c4EvenBit_one : c4EvenBit 1 = 0 := by decide

theorem c4EvenBit_toAdd : ∀ a : Multiplicative (ZMod 4), a ^ 2 = 1 →
    a.toAdd = ((2 * (c4EvenBit a).val : ℕ) : ZMod 4) := by
  let : Fintype (Multiplicative (ZMod 4)) := inferInstanceAs (Fintype (ZMod 4))
  decide

theorem binary_vectors_sq_one {d : ℕ}
    (x : Multiplicative (Fin d → ZMod 2)) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, two_nsmul]
  ext i
  change Multiplicative.toAdd x i + Multiplicative.toAdd x i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Transport a multiplicative pairing to binary coordinates and take the even bit
of its cyclic coordinate. -/
def binaryC4BilinForm {Q : Type*} [Group Q] {d : ℕ}
    (e : Q ≃* Multiplicative (Fin d → ZMod 2))
    (p : Q →* (Q →* Multiplicative (ZMod 4))) : BilinForm (ZMod 2) (Fin d → ZMod 2) := by
  let E := Fin d → ZMod 2
  let f (x y : E) := c4EvenBit (p (e.symm (Multiplicative.ofAdd x))
    (e.symm (Multiplicative.ofAdd y)))
  have hsq (a b : E) :
      (p (e.symm (Multiplicative.ofAdd a)) (e.symm (Multiplicative.ofAdd b))) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, binary_vectors_sq_one, map_one, map_one]
  have hl (x y z : E) : f (x + y) z = f x z + f y z := by
    dsimp only [f]
    rw [ofAdd_add, map_mul, map_mul, MonoidHom.mul_apply]
    exact c4EvenBit_mul _ _ (hsq x z) (hsq y z)
  have hr (x y z : E) : f x (y + z) = f x y + f x z := by
    dsimp only [f]
    rw [ofAdd_add, map_mul, map_mul]
    exact c4EvenBit_mul _ _ (hsq x y) (hsq x z)
  have hzeroL (x : E) : f 0 x = 0 := by
    dsimp only [f]
    rw [ofAdd_zero, map_one, map_one, MonoidHom.one_apply, c4EvenBit_one]
  have hzeroR (x : E) : f x 0 = 0 := by
    dsimp only [f]
    rw [ofAdd_zero, map_one, map_one, c4EvenBit_one]
  have hscalar : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact LinearMap.mk₂ _ f hl
    (fun c x y => by rcases hscalar c with rfl | rfl <;> simp [hzeroL])
    hr
    (fun c x y => by rcases hscalar c with rfl | rfl <;> simp [hzeroR])

theorem binaryC4BilinForm_apply {Q : Type*} [Group Q] {d : ℕ}
    (e : Q ≃* Multiplicative (Fin d → ZMod 2))
    (p : Q →* (Q →* Multiplicative (ZMod 4))) (x y : Fin d → ZMod 2) :
    binaryC4BilinForm e p x y =
      c4EvenBit (p (e.symm (Multiplicative.ofAdd x)) (e.symm (Multiplicative.ofAdd y))) := rfl

theorem binaryC4BilinForm_isAlt {Q : Type*} [Group Q] {d : ℕ}
    (e : Q ≃* Multiplicative (Fin d → ZMod 2))
    (p : Q →* (Q →* Multiplicative (ZMod 4))) (hp : ∀ x, p x x = 1) :
    (binaryC4BilinForm e p).IsAlt := by
  intro x
  rw [binaryC4BilinForm_apply, hp, c4EvenBit_one]

end Erdos1160

/-- info: 'Erdos1160.binaryC4BilinForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binaryC4BilinForm

/-- info: 'Erdos1160.binaryC4BilinForm_isAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binaryC4BilinForm_isAlt
