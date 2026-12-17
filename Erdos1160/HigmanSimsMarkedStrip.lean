module

public import Erdos1160.PrimeRelativeMarkedEquiv
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Comparing marked strips with common recorded words
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open PrimePresentation

variable {G H : Type*} [Group G] [Group H]

/-- The inverse-first commutator of a strip element and an ambient element,
taken in the normal strip. -/
def inverseFirstStripCommutator {S : Subgroup G} [S.Normal] (g : G) (a : S) : S :=
  a⁻¹ * (MulAut.conjNormal g).symm a

theorem coe_inverseFirstStripCommutator {S : Subgroup G} [S.Normal] (g : G) (a : S) :
    (inverseFirstStripCommutator g a : G) = inverseFirstCommutator (a : G) g := by
  simp only [inverseFirstStripCommutator, Subgroup.coe_mul, Subgroup.coe_inv,
    MulAut.conjNormal_symm_apply, inverseFirstCommutator, commutatorElement_def,
    inv_inv, mul_assoc]

/-- A marked equivalence respects conjugation if each strip generator's
commutator with the core mark is recorded by the same ordered word. -/
theorem simsMarkedStripEquiv_conj_of_words {S : Subgroup G} [S.Normal]
    {T : Subgroup H} [T.Normal] {n : ℕ}
    (e : S ≃* T) (x : Fin n → S) (y : Fin n → T)
    (hx : closure (Set.range x) = ⊤) (he : ∀ j, e (x j) = y j)
    (g : G) (h : H) (word : Fin n → List (Fin n × ℕ))
    (h₀ : ∀ j, inverseFirstStripCommutator g (x j) = evalPowerWord x (word j))
    (h₁ : ∀ j, inverseFirstStripCommutator h (y j) = evalPowerWord y (word j)) :
    ∀ s : S, e (MulAut.conjNormal g s) = MulAut.conjNormal h (e s) := by
  let a : MulAut S := MulAut.conjNormal g
  let b : MulAut T := MulAut.conjNormal h
  have hw (w : List (Fin n × ℕ)) : e (evalPowerWord x w) = evalPowerWord y w := by
    change e.toMonoidHom (evalPowerWord x w) = _
    rw [map_evalPowerWord, show e.toMonoidHom ∘ x = y from funext he]
  have hi : e.toMonoidHom.comp a.symm.toMonoidHom = b.symm.toMonoidHom.comp e.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense hx
    rintro _ ⟨j, rfl⟩
    change e (a.symm (x j)) = b.symm (e (x j))
    have hsplit : a.symm (x j) = x j * inverseFirstStripCommutator g (x j) :=
      (mul_inv_cancel_left (x j) (a.symm (x j))).symm
    calc
      _ = e (x j * inverseFirstStripCommutator g (x j)) := congrArg e hsplit
      _ = y j * evalPowerWord y (word j) := by rw [map_mul, he j, h₀ j, hw]
      _ = y j * inverseFirstStripCommutator h (y j) := by rw [h₁ j]
      _ = _ := by rw [he j, inverseFirstStripCommutator, mul_inv_cancel_left]
  intro s
  have hs : e (a.symm (a s)) = b.symm (e (a s)) := DFunLike.congr_fun hi (a s)
  rw [a.symm_apply_apply] at hs
  exact ((congrArg b hs).trans (b.apply_symm_apply _)).symm

/-- A commutator word in a strip ending at weight `u ≤ k + ξ` uses only
the coefficients at excess strictly less than `ξ`. The same ordered list
of positions is retained on both sides. -/
theorem simsStripWord_eq_of_lowerPrefix {n k u i t ξ : ℕ}
    (weight : Fin n → ℕ) (hki : k ≤ i) (ht : 0 < t) (hu : u ≤ k + ξ)
    (hweight : ∀ j, weight j ≤ u) (ord : List (Fin n))
    (c₀ c₁ : Fin n → ℕ)
    (hzero : ∀ j, weight j < i + t → c₀ j = 0 ∧ c₁ j = 0)
    (hprefix : ∀ j, i + t ≤ weight j → weight j - (i + t) < ξ → c₀ j = c₁ j) :
    ord.map (fun j => (j, c₀ j)) = ord.map (fun j => (j, c₁ j)) := by
  have he : c₀ = c₁ := by
    funext j
    by_cases hj : i + t ≤ weight j
    · exact hprefix j hj (by have hw := hweight j; omega)
    · obtain ⟨h₀, h₁⟩ := hzero j (lt_of_not_ge hj)
      exact h₀.trans h₁.symm
  rw [he]

/-- The fixed lower-excess coefficients alone transport the conjugation
words on a truncated strip. -/
theorem simsMarkedStripEquiv_conj_of_lowerPrefix {S : Subgroup G} [S.Normal]
    {T : Subgroup H} [T.Normal] {n k u t ξ : ℕ}
    (e : S ≃* T) (x : Fin n → S) (y : Fin n → T)
    (hx : closure (Set.range x) = ⊤) (he : ∀ j, e (x j) = y j)
    (g : G) (h : H) (weight : Fin n → ℕ)
    (ht : 0 < t) (hu : u ≤ k + ξ)
    (hmin : ∀ j, k ≤ weight j) (hmax : ∀ j, weight j ≤ u)
    (ord : List (Fin n)) (c₀ c₁ : Fin n → Fin n → ℕ)
    (h₀ : ∀ j, inverseFirstStripCommutator g (x j) =
      evalPowerWord x (ord.map fun l => (l, c₀ j l)))
    (h₁ : ∀ j, inverseFirstStripCommutator h (y j) =
      evalPowerWord y (ord.map fun l => (l, c₁ j l)))
    (hzero : ∀ j l, weight l < weight j + t → c₀ j l = 0 ∧ c₁ j l = 0)
    (hprefix : ∀ j l, weight j + t ≤ weight l →
      weight l - (weight j + t) < ξ → c₀ j l = c₁ j l) :
    ∀ s : S, e (MulAut.conjNormal g s) = MulAut.conjNormal h (e s) := by
  apply simsMarkedStripEquiv_conj_of_words e x y hx he g h
    (fun j => ord.map fun l => (l, c₀ j l)) h₀
  intro j
  have hw := simsStripWord_eq_of_lowerPrefix weight (hmin j) ht hu hmax
    ord (c₀ j) (c₁ j) (hzero j) (hprefix j)
  exact (h₁ j).trans (congrArg (evalPowerWord y) hw.symm)

/-- Common relative orders, lower-strip words, and commutator words for the
core marks give a generator-preserving comparison equivariant on the strip. -/
theorem exists_simsMarkedStripEquiv_of_words [Finite G] [Finite H]
    {S : Subgroup G} [S.Normal] {T : Subgroup H} [T.Normal] {n m : ℕ}
    (c : RelativeTriangularWords n) (r : Fin n → ℕ) (hr : ∀ j, 0 < r j)
    (x : Fin n → S) (y : Fin n → T)
    (hx : closure (Set.range x) = ⊤) (hy : closure (Set.range y) = ⊤)
    (hrx : ∀ j : Fin n, (generatorPrefix x j.val).relIndex
      (generatorPrefix x (j.val + 1)) = r j)
    (hry : ∀ j : Fin n, (generatorPrefix y j.val).relIndex
      (generatorPrefix y (j.val + 1)) = r j)
    (hcx : c.RealizedBy r x) (hcy : c.RealizedBy r y)
    (g : Fin m → G) (h : Fin m → H)
    (word : Fin m → Fin n → List (Fin n × ℕ))
    (h₀ : ∀ k j, inverseFirstStripCommutator (g k) (x j) = evalPowerWord x (word k j))
    (h₁ : ∀ k j, inverseFirstStripCommutator (h k) (y j) = evalPowerWord y (word k j)) :
    ∃ e : S ≃* T, (∀ j, e (x j) = y j) ∧
      ∀ k a, e (MulAut.conjNormal (g k) a) = MulAut.conjNormal (h k) (e a) := by
  obtain ⟨e, he⟩ := exists_markedMulEquiv_of_relativeWords c r hr x y hx hy
    (card_eq_prod_of_generatorPrefix_relIndex x r hx hrx)
    (card_eq_prod_of_generatorPrefix_relIndex y r hy hry) hcx hcy
  exact ⟨e, he, fun k => simsMarkedStripEquiv_conj_of_words e x y hx he
    (g k) (h k) (word k) (h₀ k) (h₁ k)⟩

end Erdos1160.Higman
