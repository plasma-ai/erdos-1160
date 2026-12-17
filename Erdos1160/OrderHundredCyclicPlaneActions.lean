module

public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.QuinaryColumns
import all Erdos1160.OrderHundredQuarticActions
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Cyclic order-four actions on the elementary abelian group of order twenty-five

The generator acts diagonally after a change of basis. Swapping the axes and
inverting the cyclic generator leave seven choices of diagonal entries.
-/

@[expose] public section

namespace Erdos1160

local notation "F" => ZMod 5
local notation "V" => (ZMod 5 × ZMod 5)
local notation "E" => Multiplicative (ZMod 5 × ZMod 5)
local notation "K" => Multiplicative (ZMod 4)
local notation "Action" => (K →* MulAut E)

private def direction (i : Fin 6) : V :=
  if i = 5 then (0, 1) else (1, (i.val : F))

private def eigenvalue (c : V × V) (i : Fin 6) : F :=
  let v := mapFromBasis c (direction i)
  if i = 5 then v.2 else v.1

private def IsEigenDirection (c : V × V) (i : Fin 6) : Prop :=
  mapFromBasis c (direction i) = eigenvalue c i • direction i ∧ eigenvalue c i ^ 4 = 1

private instance (c : V × V) (i : Fin 6) : Decidable (IsEigenDirection c i) := by
  unfold IsEigenDirection
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem exists_eigen_directions :
    ∀ c : V × V, fixesBasis 4 c →
      ∃ i : Fin 6, IsEigenDirection c i ∧ ∃ j : Fin 6, i ≠ j ∧ IsEigenDirection c j := by
  decide +kernel

private def diagonal (i : Fin 7) : F × F :=
  ![(1, 1), (1, 4), (4, 4), (1, 2), (4, 2), (2, 2), (2, 3)] i

private def actionExponent (invert : Bool) : ℕ := if invert then 3 else 1

private theorem exists_normalized_diagonal :
    ∀ a b : F, a ^ 4 = 1 → b ^ 4 = 1 →
      ∃ (i : Fin 7) (swap invert : Bool),
        diagonal i =
          (if swap then (b ^ actionExponent invert, a ^ actionExponent invert)
           else (a ^ actionExponent invert, b ^ actionExponent invert)) := by
  decide +kernel

private theorem directions_det_ne_zero :
    ∀ i j : Fin 6, i ≠ j → quinaryColumnsDet (direction i, direction j) ≠ 0 := by
  decide +kernel

private abbrev generator : K := Multiplicative.ofAdd (1 : ZMod 4)

private theorem action_eq_of_generator_eq {φ ψ : Action} (h : φ generator = ψ generator) :
    φ = ψ := by
  have hcases : ∀ k : K, k = 1 ∨ k = generator ∨ k = generator ^ 2 ∨ k = generator ^ 3 := by
    decide +kernel
  apply MonoidHom.ext
  intro k
  rcases hcases k with rfl | rfl | rfl | rfl <;> simp only [map_one, map_pow, h]

private def relabelComplement (invert : Bool) : K ≃* K :=
  if invert then MulEquiv.inv K else MulEquiv.refl K

private theorem relabelComplement_symm_generator (invert : Bool) :
    (relabelComplement invert).symm generator = generator ^ actionExponent invert := by
  cases invert <;> decide +kernel

private theorem aut_pow_on_eigenvector (a : MulAut E) (v : V) (r : F)
    (h : (a (Multiplicative.ofAdd v)).toAdd = r • v) (n : ℕ) :
    ((a ^ n) (Multiplicative.ofAdd v)).toAdd = r ^ n • v := by
  let additive : V ≃+ V := a.toAdditive
  let f := additive.toAddMonoidHom.toZModLinearMap 5
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ' a, MulAut.mul_apply]
      change f (((a ^ n) (Multiplicative.ofAdd v)).toAdd) = _
      rw [ih, map_smul]
      change r ^ n • (a (Multiplicative.ofAdd v)).toAdd = _
      rw [h, smul_smul, pow_succ]

private theorem exists_normalized_basis (a : MulAut E) (ha : a ^ 4 = 1) :
    ∃ (d : Fin 7) (invert : Bool) (u v : V), quinaryColumnsDet (u, v) ≠ 0 ∧
      ((a ^ actionExponent invert) (Multiplicative.ofAdd u)).toAdd = (diagonal d).1 • u ∧
      ((a ^ actionExponent invert) (Multiplicative.ofAdd v)).toAdd = (diagonal d).2 • v := by
  have hfix : fixesBasis 4 (basisImages a) := by
    dsimp only [fixesBasis]
    rw [← aut_pow_eq_iterate, ← aut_pow_eq_iterate, ha]
    exact ⟨rfl, rfl⟩
  obtain ⟨i, hi, j, hij, hj⟩ := exists_eigen_directions (basisImages a) hfix
  obtain ⟨hei, hri⟩ := hi
  obtain ⟨hej, hrj⟩ := hj
  rw [← aut_eq_mapFromBasis] at hei hej
  obtain ⟨d, swap, invert, hd⟩ := exists_normalized_diagonal _ _ hri hrj
  cases swap with
  | false =>
      refine ⟨d, invert, direction i, direction j, directions_det_ne_zero i j hij, ?_, ?_⟩
      · simpa [hd] using aut_pow_on_eigenvector a _ _ hei (actionExponent invert)
      · simpa [hd] using aut_pow_on_eigenvector a _ _ hej (actionExponent invert)
  | true =>
      refine ⟨d, invert, direction j, direction i, directions_det_ne_zero j i hij.symm, ?_, ?_⟩
      · simpa [hd] using aut_pow_on_eigenvector a _ _ hej (actionExponent invert)
      · simpa [hd] using aut_pow_on_eigenvector a _ _ hei (actionExponent invert)

private def diagonalColumns (d : Fin 7) : V × V :=
  (((diagonal d).1, 0), (0, (diagonal d).2))

private theorem exists_normalized_action (φ : Action) :
    ∃ (d : Fin 7) (ψ : Action), basisImages (ψ generator) = diagonalColumns d ∧
      Nonempty (E ⋊[φ] K ≃* E ⋊[ψ] K) := by
  have h4 : (φ generator) ^ 4 = 1 := by
    rw [← map_pow, show generator ^ 4 = 1 by decide +kernel, map_one]
  obtain ⟨d, invert, u, v, hdet, hu, hv⟩ := exists_normalized_basis (φ generator) h4
  let e := quinaryColumnsMulAut (u, v) hdet
  let t := relabelComplement invert
  let ψ : Action := MonoidHom.comp (MulAut.congr e.symm) (φ.comp t.symm)
  refine ⟨d, ψ, ?_, ⟨SemidirectProduct.congr' e.symm t⟩⟩
  have he (r s : F) :
      (e (Multiplicative.ofAdd (r, s))).toAdd = r • u + s • v :=
    quinaryColumnsMulAut_apply (u, v) hdet (r, s)
  have heFirst (r : F) : e (Multiplicative.ofAdd (r, 0)) = Multiplicative.ofAdd (r • u) := by
    apply Multiplicative.toAdd.injective
    change (e (Multiplicative.ofAdd (r, 0))).toAdd = r • u
    simpa only [zero_smul, add_zero] using he r 0
  have heSecond (s : F) : e (Multiplicative.ofAdd (0, s)) = Multiplicative.ofAdd (s • v) := by
    apply Multiplicative.toAdd.injective
    change (e (Multiplicative.ofAdd (0, s))).toAdd = s • v
    simpa only [zero_smul, zero_add] using he 0 s
  have hmove (x : E) :
      e (ψ generator x) = ((φ generator) ^ actionExponent invert) (e x) := by
    change e (e.symm (φ ((relabelComplement invert).symm generator) (e x))) = _
    rw [e.apply_symm_apply, relabelComplement_symm_generator, map_pow]
  have hfirst :
      ψ generator (Multiplicative.ofAdd firstAxis) = Multiplicative.ofAdd ((diagonal d).1, 0) := by
    apply e.injective
    rw [hmove, show firstAxis = (1, 0) from rfl, heFirst, heFirst, one_smul]
    exact congrArg Multiplicative.ofAdd hu
  have hsecond :
      ψ generator (Multiplicative.ofAdd secondAxis) = Multiplicative.ofAdd (0, (diagonal d).2) := by
    apply e.injective
    rw [hmove, show secondAxis = (0, 1) from rfl, heSecond, heSecond, one_smul]
    exact congrArg Multiplicative.ofAdd hv
  exact Prod.ext (congrArg Multiplicative.toAdd hfirst) (congrArg Multiplicative.toAdd hsecond)

/-- At most seven semidirect product types arise from cyclic order-four actions on the
elementary abelian group of order twenty-five. -/
theorem exists_representatives_quinary_plane_cyclic_four_actions :
    let Complement := Multiplicative (ZMod 4)
    let Kernel := Multiplicative (ZMod 5 × ZMod 5)
    ∃ rep : Fin 7 → (Complement →* MulAut Kernel), ∀ φ : Complement →* MulAut Kernel, ∃ i,
      Nonempty (Kernel ⋊[φ] Complement ≃* Kernel ⋊[rep i] Complement) := by
  classical
  let rep (i : Fin 7) : Action :=
    if h : ∃ ψ : Action, basisImages (ψ generator) = diagonalColumns i then h.choose else 1
  refine ⟨rep, fun φ => ?_⟩
  obtain ⟨i, ψ, hψ, hIso⟩ := exists_normalized_action φ
  have h : ∃ ρ : Action, basisImages (ρ generator) = diagonalColumns i := ⟨ψ, hψ⟩
  have hrep : rep i = ψ := by
    dsimp only [rep]
    rw [dite_eq_left h]
    exact action_eq_of_generator_eq (basisImages_injective (h.choose_spec.trans hψ.symm))
  exact ⟨i, hrep.symm ▸ hIso⟩

end Erdos1160

/--
info: 'Erdos1160.exists_representatives_quinary_plane_cyclic_four_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_representatives_quinary_plane_cyclic_four_actions
