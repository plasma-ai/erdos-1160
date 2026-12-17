module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Sign actions of the Klein four group on the quinary plane

A diagonal action has one sign character per coordinate. Changing the Klein
four generators and exchanging the coordinates leaves four possibilities.
-/

@[expose] public section

namespace Erdos1160

local notation "KleinCoordinates" => ZMod 2 × ZMod 2
local notation "Klein" => Multiplicative KleinCoordinates
local notation "Plane" => ZMod 5 × ZMod 5
local notation "V" => Multiplicative Plane
local notation "Action" => Klein →* MulAut V

/-- The sign of the character with coefficients `a` evaluated at `g`. -/
def quinaryKleinSign (a g : KleinCoordinates) : ZMod 5 :=
  if a.1 * g.1 + a.2 * g.2 = 0 then 1 else -1

private theorem sign_add : ∀ t u : ZMod 2,
    (if t + u = 0 then (1 : ZMod 5) else -1) =
      (if t = 0 then 1 else -1) * (if u = 0 then 1 else -1) := by
  decide +kernel

private theorem kleinSign_add (a g h : KleinCoordinates) :
    quinaryKleinSign a (g + h) = quinaryKleinSign a g * quinaryKleinSign a h := by
  have hdot : a.1 * (g + h).1 + a.2 * (g + h).2 =
      (a.1 * g.1 + a.2 * g.2) + (a.1 * h.1 + a.2 * h.2) := by
    change a.1 * (g.1 + h.1) + a.2 * (g.2 + h.2) = _
    rw [mul_add, mul_add, add_add_add_comm]
  unfold quinaryKleinSign
  rw [hdot]
  exact sign_add _ _

private theorem kleinSign_square (a g : KleinCoordinates) :
    quinaryKleinSign a g * quinaryKleinSign a g = 1 := by
  unfold quinaryKleinSign
  split <;> simp

private def scaleCoordinates (r s : ZMod 5) (v : V) : V :=
  Multiplicative.ofAdd (r * v.toAdd.1, s * v.toAdd.2)

private theorem scaleCoordinates_involutive (r s : ZMod 5) (hr : r * r = 1)
    (hs : s * s = 1) : Function.Involutive (scaleCoordinates r s) := by
  intro v
  apply Multiplicative.toAdd.injective
  change (r * (r * v.toAdd.1), s * (s * v.toAdd.2)) = v.toAdd
  apply Prod.ext
  · change r * (r * v.toAdd.1) = v.toAdd.1
    rw [← mul_assoc, hr, one_mul]
  · change s * (s * v.toAdd.2) = v.toAdd.2
    rw [← mul_assoc, hs, one_mul]

private def scaleBySigns (r s : ZMod 5) (hr : r * r = 1) (hs : s * s = 1) : MulAut V where
  toFun := scaleCoordinates r s
  invFun := scaleCoordinates r s
  left_inv := scaleCoordinates_involutive r s hr hs
  right_inv := scaleCoordinates_involutive r s hr hs
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (mul_add r u.toAdd.1 v.toAdd.1) (mul_add s u.toAdd.2 v.toAdd.2)

/-- The diagonal Klein four action with sign characters `a` and `b`. -/
@[no_expose] def quinaryKleinSignAction (a b : KleinCoordinates) : Action where
  toFun g := scaleBySigns (quinaryKleinSign a g.toAdd) (quinaryKleinSign b g.toAdd)
    (kleinSign_square a g.toAdd) (kleinSign_square b g.toAdd)
  map_one' := by
    apply MulEquiv.ext
    intro v
    apply Multiplicative.toAdd.injective
    change (quinaryKleinSign a 0 * v.toAdd.1, quinaryKleinSign b 0 * v.toAdd.2) = v.toAdd
    simp [quinaryKleinSign]
  map_mul' g h := by
    apply MulEquiv.ext
    intro v
    rw [MulAut.mul_apply]
    apply Multiplicative.toAdd.injective
    change
      (quinaryKleinSign a (g.toAdd + h.toAdd) * v.toAdd.1,
        quinaryKleinSign b (g.toAdd + h.toAdd) * v.toAdd.2) =
      (quinaryKleinSign a g.toAdd * (quinaryKleinSign a h.toAdd * v.toAdd.1),
        quinaryKleinSign b g.toAdd * (quinaryKleinSign b h.toAdd * v.toAdd.2))
    rw [kleinSign_add, kleinSign_add, mul_assoc, mul_assoc]

/-- A diagonal sign action multiplies each coordinate by its character value. -/
theorem quinaryKleinSignAction_apply (a b : KleinCoordinates) (g : Klein) (v : V) :
    (quinaryKleinSignAction a b g v).toAdd =
      (quinaryKleinSign a g.toAdd * v.toAdd.1, quinaryKleinSign b g.toAdd * v.toAdd.2) :=
  (rfl)

private def representativeCharacters (i : Fin 4) : KleinCoordinates × KleinCoordinates :=
  if i = 0 then (0, 0)
  else if i = 1 then ((1, 0), 0)
  else if i = 2 then ((1, 0), (1, 0))
  else ((1, 0), (0, 1))

private def applyColumns (c : KleinCoordinates × KleinCoordinates) (g : KleinCoordinates) :
    KleinCoordinates :=
  (c.1.1 * g.1 + c.2.1 * g.2, c.1.2 * g.1 + c.2.2 * g.2)

private def columnsAddHom (c : KleinCoordinates × KleinCoordinates) :
    KleinCoordinates →+ KleinCoordinates where
  toFun := applyColumns c
  map_zero' := by simp [applyColumns]
  map_add' x y := by
    apply Prod.ext
    · change c.1.1 * (x.1 + y.1) + c.2.1 * (x.2 + y.2) =
        (c.1.1 * x.1 + c.2.1 * x.2) + (c.1.1 * y.1 + c.2.1 * y.2)
      rw [mul_add, mul_add, add_add_add_comm]
    · change c.1.2 * (x.1 + y.1) + c.2.2 * (x.2 + y.2) =
        (c.1.2 * x.1 + c.2.2 * x.2) + (c.1.2 * y.1 + c.2.2 * y.2)
      rw [mul_add, mul_add, add_add_add_comm]

set_option synthInstance.maxSize 512 in
private theorem columns_injective :
    ∀ c : KleinCoordinates × KleinCoordinates, c.1 ≠ 0 → c.2 ≠ 0 → c.1 ≠ c.2 →
      ∀ x y, applyColumns c x = applyColumns c y → x = y := by
  decide +kernel

private noncomputable def columnsEquiv (c : KleinCoordinates × KleinCoordinates)
    (h₁ : c.1 ≠ 0) (h₂ : c.2 ≠ 0) (h₁₂ : c.1 ≠ c.2) : Klein ≃* Klein :=
  let hinj : Function.Injective (columnsAddHom c) := fun x y h =>
    columns_injective c h₁ h₂ h₁₂ x y h
  (AddEquiv.ofBijective (columnsAddHom c) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩).toMultiplicative

private def dot (a g : KleinCoordinates) : ZMod 2 := a.1 * g.1 + a.2 * g.2

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 4000 in
private theorem sign_normal_forms :
    ∀ a b : KleinCoordinates, ∃ (i : Fin 4) (c : KleinCoordinates × KleinCoordinates) (swap : Bool),
      c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ c.1 ≠ c.2 ∧
        ∀ g, dot (if swap then b else a) g = dot (representativeCharacters i).1 (applyColumns c g) ∧
          dot (if swap then a else b) g = dot (representativeCharacters i).2 (applyColumns c g) := by
  decide +kernel

private def permuteCoordinates : V ≃* V :=
  (show Plane ≃+ Plane from AddEquiv.prodComm).toMultiplicative

/-- Four diagonal actions represent every pair of Klein four sign characters, up to
isomorphism of semidirect products. -/
theorem exists_representatives_quinary_klein_sign_actions :
    ∃ rep : Fin 4 → Action, ∀ a b : KleinCoordinates, ∃ i,
      Nonempty (V ⋊[quinaryKleinSignAction a b] Klein ≃* V ⋊[rep i] Klein) := by
  let rep (i : Fin 4) : Action :=
    quinaryKleinSignAction (representativeCharacters i).1 (representativeCharacters i).2
  refine ⟨rep, ?_⟩
  intro a b
  obtain ⟨i, c, swap, h₁, h₂, h₁₂, h⟩ := sign_normal_forms a b
  let e := columnsEquiv c h₁ h₂ h₁₂
  have he (g : Klein) : (e g).toAdd = applyColumns c g.toAdd := rfl
  refine ⟨i, ?_⟩
  cases swap
  · refine ⟨SemidirectProduct.congr (MulEquiv.refl V) e ?_⟩
    intro g
    apply MulEquiv.ext
    intro v
    apply Multiplicative.toAdd.injective
    change (quinaryKleinSignAction a b g v).toAdd = (rep i (e g) v).toAdd
    have hm := h g.toAdd
    simp only [Bool.false_eq_true, ite_false, ← he g, dot] at hm
    change (quinaryKleinSignAction a b g v).toAdd =
      (quinaryKleinSignAction (representativeCharacters i).1 (representativeCharacters i).2 (e g) v).toAdd
    rw [quinaryKleinSignAction_apply, quinaryKleinSignAction_apply]
    simp only [quinaryKleinSign, hm.1, hm.2]
  · refine ⟨SemidirectProduct.congr permuteCoordinates e ?_⟩
    intro g
    apply MulEquiv.ext
    intro v
    apply Multiplicative.toAdd.injective
    change (permuteCoordinates (quinaryKleinSignAction a b g v)).toAdd =
      (quinaryKleinSignAction (representativeCharacters i).1 (representativeCharacters i).2
        (e g) (permuteCoordinates v)).toAdd
    have hm := h g.toAdd
    simp only [ite_true, ← he g, dot] at hm
    change ((quinaryKleinSignAction a b g v).toAdd.2, (quinaryKleinSignAction a b g v).toAdd.1) = _
    rw [quinaryKleinSignAction_apply,
      quinaryKleinSignAction_apply (representativeCharacters i).1 (representativeCharacters i).2]
    change (quinaryKleinSign b g.toAdd * v.toAdd.2, quinaryKleinSign a g.toAdd * v.toAdd.1) = _
    simp only [quinaryKleinSign, hm.1, hm.2]
    rfl

end Erdos1160
