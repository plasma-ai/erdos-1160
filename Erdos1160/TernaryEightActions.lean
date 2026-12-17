module

public import Erdos1160.OrderEightEncoding
public import Erdos1160.TernaryDiagonalCertificate
public import Mathlib.GroupTheory.SemidirectProduct
import all Erdos1160.TernaryKleinActions
import Erdos1160.TernaryOrderEightCertificate

/-!
# Actions of order-eight groups on the ternary plane

The action comes from the images of the chosen generators. A conjugacy
certificate for these linear actions gives semidirect product representatives.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private abbrev PlaneGroup := Multiplicative TernaryPlane

private def actionLinearOf {P : Type} [Group P] (φ : P →* MulAut PlaneGroup) (x : P) :
    TernaryPlane →ₗ[ZMod 3] TernaryPlane :=
  let f : TernaryPlane →+ TernaryPlane := (φ x).toAdditive.toAddMonoidHom
  f.toZModLinearMap 3

private theorem actionLinearOf_mul {P : Type} [Group P] (φ : P →* MulAut PlaneGroup) (x y : P) :
    actionLinearOf φ (x * y) = (actionLinearOf φ x).comp (actionLinearOf φ y) := by
  apply LinearMap.ext
  intro v
  change Multiplicative.toAdd (φ (x * y) (Multiplicative.ofAdd v)) =
    Multiplicative.toAdd (φ x (φ y (Multiplicative.ofAdd v)))
  rw [map_mul, MulAut.mul_apply]

private theorem actionLinearOf_one {P : Type} [Group P] (φ : P →* MulAut PlaneGroup) :
    actionLinearOf φ 1 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change Multiplicative.toAdd (φ 1 (Multiplicative.ofAdd v)) = v
  rw [map_one]
  rfl

private noncomputable def actionColumnsOf {P : Type} [Group P] (φ : P →* MulAut PlaneGroup) (x : P) :
    TernaryColumns := columns (actionLinearOf φ x)

private theorem actionColumnsOf_mul {P : Type} [Group P] (φ : P →* MulAut PlaneGroup) (x y : P) :
    actionColumnsOf φ (x * y) = ternaryColumnsComp (actionColumnsOf φ x) (actionColumnsOf φ y) := by
  rw [actionColumnsOf, actionLinearOf_mul, columns_comp, actionColumnsOf, actionColumnsOf]

private theorem actionColumnsOf_one {P : Type} [Group P] (φ : P →* MulAut PlaneGroup) :
    actionColumnsOf φ 1 = ternaryColumnsId := by
  rw [actionColumnsOf, actionLinearOf_one]
  rfl

private theorem action_eq_of_actionColumns_eq {P : Type} [Group P]
    {φ ψ : P →* MulAut PlaneGroup} (h : ∀ x, actionColumnsOf φ x = actionColumnsOf ψ x) :
    φ = ψ := by
  apply MonoidHom.ext
  intro x
  have hx := columns_injective (h x)
  apply MulEquiv.ext
  intro v
  exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hx (Multiplicative.toAdd v))

private theorem conjugate_action_columns {P : Type} [Group P] (φ : P →* MulAut PlaneGroup)
    (m : P → TernaryColumns) (s : TernaryColumns)
    (hs : ∀ v : TernaryPlane, ternaryColumnsApply s v = 0 → v = 0)
    (h : ∀ x, ternaryColumnsComp (actionColumnsOf φ x) s = ternaryColumnsComp s (m x)) :
    ∃ ψ : P →* MulAut PlaneGroup, (∀ x, actionColumnsOf ψ x = m x) ∧
      Nonempty ((PlaneGroup ⋊[φ] P) ≃* PlaneGroup ⋊[ψ] P) := by
  let f := linearOfColumns s
  have hf : Function.Injective f := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hs
    change f (a - b) = 0
    rw [map_sub, hab, sub_self]
  let S := LinearEquiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  let e : PlaneGroup ≃* PlaneGroup := S.symm.toAddEquiv.toMultiplicative
  let ψ : P →* MulAut PlaneGroup := (MulAut.congr e).toMonoidHom.comp
    (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
  refine ⟨ψ, ?_, ⟨SemidirectProduct.congr' e (MulEquiv.refl P)⟩⟩
  intro x
  have hfg : (actionLinearOf φ x).comp f = f.comp (linearOfColumns (m x)) := by
    apply columns_injective
    simpa only [columns_comp, columns_linearOfColumns, f, actionColumnsOf] using h x
  have hψ : actionLinearOf ψ x = linearOfColumns (m x) := by
    apply LinearMap.ext
    intro v
    have he := DFunLike.congr_fun hfg v
    change actionLinearOf φ x (S v) = S (linearOfColumns (m x) v) at he
    change S.symm (actionLinearOf φ x (S v)) = linearOfColumns (m x) v
    rw [he, S.symm_apply_apply]
  simp only [actionColumnsOf, hψ, columns_linearOfColumns]

private theorem actionColumnsOf_pow {P : Type} [Group P] (φ : P →* MulAut PlaneGroup)
    (x : P) (n : ℕ) : actionColumnsOf φ (x ^ n) = ternaryColumnsPow (actionColumnsOf φ x) n := by
  induction n with
  | zero => rw [pow_zero, actionColumnsOf_one, ternaryColumnsPow]
  | succ n ih => rw [pow_succ, actionColumnsOf_mul, ih, ternaryColumnsPow]

private theorem actionColumnsOf_orderEightMatrix (i : Fin 5)
    (φ : OrderEightParent i →* MulAut PlaneGroup) (x : OrderEightParent i) :
    actionColumnsOf φ x = orderEightActionMatrix i (fun j => actionColumnsOf φ (orderEightGen i j)) x := by
  conv_lhs => rw [orderEight_gen_factorization i x]
  simp only [actionColumnsOf_mul, actionColumnsOf_pow, orderEightActionMatrix]

private noncomputable def normalizedAction (i : Fin 5) (m : OrderEightParent i → TernaryColumns) :
    OrderEightParent i →* MulAut PlaneGroup := by
  classical
  exact if h : ∃ φ, ∀ x, actionColumnsOf φ x = m x then h.choose else 1

private theorem normalizedAction_eq (i : Fin 5) (m : OrderEightParent i → TernaryColumns)
    (φ : OrderEightParent i →* MulAut PlaneGroup) (hφ : ∀ x, actionColumnsOf φ x = m x) :
    normalizedAction i m = φ := by
  classical
  have h : ∃ ψ : OrderEightParent i →* MulAut PlaneGroup, ∀ x, actionColumnsOf ψ x = m x := ⟨φ, hφ⟩
  rw [normalizedAction, dite_eq_left h]
  exact action_eq_of_actionColumns_eq fun x => (h.choose_spec x).trans (hφ x).symm

/-- At most seventy-six group models cover the semidirect products of the
ternary plane by the five groups of order eight. -/
theorem exists_representatives_ternary_plane_eight_actions :
    ∃ rep : Fin 76 → FiniteGrp.{0},
      ∀ (i : Fin 5) (φ : OrderEightParent i →* MulAut (Multiplicative TernaryPlane)),
        ∃ r, Nonempty (((Multiplicative TernaryPlane) ⋊[φ] (OrderEightParent i)) ≃* rep r) := by
  let chart := ternaryEightRepresentative
  let (i : Fin 5) (φ : OrderEightParent i →* MulAut PlaneGroup) :
      Finite (PlaneGroup ⋊[φ] (OrderEightParent i)) :=
    Finite.of_equiv (PlaneGroup × OrderEightParent i) SemidirectProduct.equivProd.symm
  let repAction (r : Fin 76) := normalizedAction (chart r).1
    (orderEightActionMatrix (chart r).1 (chart r).2)
  let rep (r : Fin 76) := FiniteGrp.of (PlaneGroup ⋊[repAction r] (OrderEightParent (chart r).1))
  refine ⟨rep, ?_⟩
  intro i φ
  let t (j : Fin 3) := actionColumnsOf φ (orderEightGen i j)
  have ht (x : OrderEightParent i) : actionColumnsOf φ x = orderEightActionMatrix i t x :=
    actionColumnsOf_orderEightMatrix i φ x
  have hOne : orderEightActionMatrix i t (0 : Fin 8) = ternaryColumnsId :=
    (ht 1).symm.trans (actionColumnsOf_one φ)
  have hMul (x y : OrderEightParent i) : orderEightActionMatrix i t (x * y) =
      ternaryColumnsComp (orderEightActionMatrix i t x) (orderEightActionMatrix i t y) := by
    rw [← ht (x * y), ← ht x, ← ht y, actionColumnsOf_mul]
  have hGen (j : Fin 3) : orderEightActionMatrix i t (orderEightGen i j) = t j :=
    (ht (orderEightGen i j)).symm
  have hValid : TernaryEightValid i t := by
    unfold TernaryEightValid
    exact ⟨hOne, hMul⟩
  obtain ⟨r, hI, s, hs, h⟩ := ternaryEightCoverage i t hValid hGen
  change (chart r).1 = i at hI
  subst i
  obtain ⟨ψ, hψ, ⟨e⟩⟩ := conjugate_action_columns φ
    (orderEightActionMatrix (chart r).1 (chart r).2) s hs (by
      intro x
      rw [ht x]
      exact h x)
  have hψrep := normalizedAction_eq (chart r).1 (orderEightActionMatrix (chart r).1 (chart r).2) ψ hψ
  refine ⟨r, ?_⟩
  change Nonempty (_ ≃* PlaneGroup ⋊[repAction r] (OrderEightParent (chart r).1))
  change repAction r = ψ at hψrep
  rw [hψrep]
  exact ⟨e⟩

/-- info: 'Erdos1160.exists_representatives_ternary_plane_eight_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_representatives_ternary_plane_eight_actions

end Erdos1160
