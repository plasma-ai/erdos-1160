module

public import Erdos1160.OrderEightEncoding
public import Erdos1160.TernaryDiagonalCertificate
import all Erdos1160.TernaryEightActions
import all Erdos1160.TernaryKleinActions
import Erdos1160.TernaryOrderEightCertificate

/-!
# Conjugacy representatives of ternary plane actions

The order-eight chart records an invertible matrix intertwining each action
with its representative. Keeping the resulting conjugating automorphism
also classifies restrictions of actions from a larger group.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Plane := Multiplicative TernaryPlane

private theorem action_columns_of_conjugate {P : Type} [Group P] (φ : P →* MulAut Plane)
    (m : P → TernaryColumns) (s : TernaryColumns)
    (hs : ∀ v : TernaryPlane, ternaryColumnsApply s v = 0 → v = 0)
    (h : ∀ x, ternaryColumnsComp (actionColumnsOf φ x) s = ternaryColumnsComp s (m x)) :
    ∃ e : MulAut Plane, ∀ x, actionColumnsOf ((MulAut.congr e).toMonoidHom.comp φ) x = m x := by
  let f := linearOfColumns s
  have hf : Function.Injective f := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hs
    change f (a - b) = 0
    rw [map_sub, hab, sub_self]
  let S := LinearEquiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  let e : MulAut Plane := S.symm.toAddEquiv.toMultiplicative
  let ψ : P →* MulAut Plane := (MulAut.congr e).toMonoidHom.comp φ
  refine ⟨e, ?_⟩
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
  simp only [show (MulAut.congr e).toMonoidHom.comp φ = ψ from rfl,
    actionColumnsOf, hψ, columns_linearOfColumns]

/-- The five order-eight groups have at most seventy-six actions on the
ternary plane up to conjugation by automorphisms of the plane. -/
theorem exists_conjugacy_chart_ternary_plane_order_eight :
    ∃ (I : Fin 5 → Type) (_ : ∀ i, Finite (I i))
      (rep : ∀ i, I i → OrderEightParent i →* MulAut (Multiplicative TernaryPlane)),
      Nat.card (Σ i, I i) ≤ 76 ∧
        ∀ i (φ : OrderEightParent i →* MulAut (Multiplicative TernaryPlane)),
          ∃ r : I i, ∃ e : MulAut (Multiplicative TernaryPlane),
            (MulAut.congr e).toMonoidHom.comp φ = rep i r := by
  let chart := ternaryEightRepresentative
  let I (i : Fin 5) := {r : Fin 76 // (chart r).1 = i}
  let rep (i : Fin 5) (r : I i) := normalizedAction i (orderEightActionMatrix i (chart r.val).2)
  refine ⟨I, inferInstance, rep, ?_, ?_⟩
  · rw [← Nat.card_fin 76]
    refine Nat.card_le_card_of_injective (fun x : Σ i, I i => x.2.val) ?_
    rintro ⟨i, r, hr⟩ ⟨j, s, hs⟩ h
    change r = s at h
    subst s
    have hij : i = j := hr.symm.trans hs
    cases hij
    rfl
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
  have hValid : TernaryEightValid i t := ⟨hOne, hMul⟩
  obtain ⟨r, hI, s, hs, h⟩ := ternaryEightCoverage i t hValid hGen
  obtain ⟨e, he⟩ := action_columns_of_conjugate φ (orderEightActionMatrix i (chart r).2) s hs (by
    intro x
    rw [ht]
    exact h x)
  refine ⟨⟨r, hI⟩, e, ?_⟩
  exact (normalizedAction_eq i (orderEightActionMatrix i (chart r).2) _ he).symm

end Erdos1160

/-- info: 'Erdos1160.exists_conjugacy_chart_ternary_plane_order_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_conjugacy_chart_ternary_plane_order_eight
