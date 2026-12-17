module

public import Erdos1160.Order2268SylowAction
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Option
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Logic.Equiv.Option

/-!
# Ordered coset models for the Sylow action at order 2268
-/

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160

abbrev Order2268CosetData (A : Type*) [Group A] :=
  A ⊕ (Fin 3 → {H : Subgroup A // Nat.card H = 9})

namespace Order2268CosetData

variable {A : Type*} [Group A]

def rows : Order2268CosetData A → ℕ
  | .inl _ => 1
  | .inr _ => 3

def subgroup : (d : Order2268CosetData A) → Fin d.rows → Subgroup A
  | .inl a, _ => zpowers a
  | .inr H, i => (H i).val

abbrev Space (d : Order2268CosetData A) :=
  Option (Σ i : Fin d.rows, A ⧸ d.subgroup i)

def rep (d : Order2268CosetData A) (i : Fin d.rows) : d.Space :=
  some ⟨i, QuotientGroup.mk (1 : A)⟩

private theorem equivFromOrbits {Y : Type*} [MulAction A Y] {d : Order2268CosetData A}
    (f : Fin d.rows ≃ orbitRel.Quotient A Y)
    (h : ∀ i, d.subgroup i = stabilizer A (f i).out) :
    ∃ e : (Σ i : Fin d.rows, A ⧸ d.subgroup i) ≃ Y, ∀ (a : A) x, e (a • x) = a • e x := by
  let eqv (H K : Subgroup A) (hk : H = K) : (A ⧸ H) ≃ (A ⧸ K) := hk ▸ Equiv.refl _
  have commute (H K : Subgroup A) (hk : H = K) (a : A) (q : A ⧸ H) :
      eqv H K hk (a • q) = a • eqv H K hk q := by subst K; rfl
  let e := (Equiv.sigmaCongr f (fun i => eqv _ _ (h i))).trans
    (selfEquivSigmaOrbitsQuotientStabilizer A Y).symm
  refine ⟨e, fun a ⟨i, q⟩ => ?_⟩
  change ofQuotientStabilizer A (f i).out (eqv _ _ (h i) (a • q)) =
    a • ofQuotientStabilizer A (f i).out (eqv _ _ (h i) q)
  rw [commute, ofQuotientStabilizer_smul]

private theorem existsCosetEquiv {Y : Type*} [Finite Y] [MulAction A Y] (hY : Nat.card Y = 27)
    (hO : ∀ y : Y,
      (Nat.card (orbit A y) = 9 ∧ Nat.card (stabilizer A y) = 9) ∨
      (Nat.card (orbit A y) = 27 ∧ Nat.card (stabilizer A y) = 3)) :
    ∃ (d : Order2268CosetData A) (e : (Σ i : Fin d.rows, A ⧸ d.subgroup i) ≃ Y),
      ∀ (a : A) x, e (a • x) = a • e x := by
  classical
  let Ω := orbitRel.Quotient A Y
  let _ : Fintype Ω := Fintype.ofFinite _
  let n (ω : Ω) := Nat.card (orbit A ω.out)
  have hs : ∑ ω, n ω = 27 := by
    rw [← hY, Nat.card_congr (selfEquivSigmaOrbits A Y), Nat.card_sigma]
  by_cases h : ∃ ω : Ω, n ω = 27
  · obtain ⟨ω, hω⟩ := h
    have hu : orbit A ω.out = Set.univ := (Set.eq_univ_iff_ncard _).2 (by
      exact hω.trans hY.symm)
    have hu' (v : Ω) : v = ω := by
      have hm : v.out ∈ orbit A ω.out := hu ▸ Set.mem_univ _
      have he := Quotient.sound (show orbitRel A Y v.out ω.out from hm)
      exact (Quotient.out_eq v).symm.trans (he.trans (Quotient.out_eq ω))
    let f : Fin 1 ≃ Ω :=
      ⟨fun _ => ω, fun _ => 0, fun i => Subsingleton.elim _ i, fun v => (hu' v).symm⟩
    have hc : Nat.card (stabilizer A ω.out) = 3 := by
      rcases hO ω.out with hh | hh
      · change Nat.card (orbit A ω.out) = 27 at hω
        omega
      · exact hh.2
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨a, ha⟩ := ((stabilizer A ω.out).isCyclic_iff_exists_zpowers_eq_top).1
      (isCyclic_of_prime_card hc)
    let d : Order2268CosetData A := .inl a
    exact ⟨d, equivFromOrbits (d := d) f (fun _ => ha)⟩
  · have hn (v : Ω) : n v = 9 ∧ Nat.card (stabilizer A v.out) = 9 :=
      (hO v.out).resolve_right fun hv => h ⟨v, hv.1⟩
    simp only [funext (fun v => (hn v).1), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card] at hs
    have hcard : Nat.card Ω = 3 := by omega
    let f := (finCongr hcard.symm).trans (Finite.equivFin Ω).symm
    let d : Order2268CosetData A := .inr (fun i => ⟨stabilizer A (f i).out, (hn (f i)).2⟩)
    exact ⟨d, equivFromOrbits (d := d) f (fun _ => rfl)⟩

/-- The marked Sylow action is equivariantly isomorphic to one of the ordered
coset models for any choice of isomorphism with the base stabilizer. -/
theorem exists_sylow_equiv {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 2268) (P : Sylow 3 G) (m : A ≃* P) :
    ∃ (d : Order2268CosetData A) (e : d.Space ≃ Sylow 3 G),
      e none = P ∧ ∀ (a : A) x, e (a • x) = (m a : G) • e x := by
  classical
  let Y := {Q : Sylow 3 G // Q ≠ P}
  have hfix (a : A) : (m a : G) • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (P.le_normalizer (m a).property)
  let act (a : A) (y : Y) : Y := ⟨(m a : G) • y.val, fun h =>
    y.property ((MulAction.injective (m a : G)) (h.trans (hfix a).symm))⟩
  let _ : MulAction A Y :=
    { smul := act
      one_smul := fun y => Subtype.ext (by change (m 1 : G) • y.val = y.val; simp)
      mul_smul := fun a b y => Subtype.ext (by
        change (m (a * b) : G) • y.val = (m a : G) • (m b : G) • y.val
        simp [mul_smul]) }
  have hY : Nat.card Y = 27 := by
    have h := Nat.card_congr (Equiv.optionSubtypeNe P)
    change Nat.card (Option Y) = Nat.card (Sylow 3 G) at h
    rw [Finite.card_option, order2268_card_sylow_three hG] at h
    omega
  have hO (y : Y) : (Nat.card (orbit A y) = 9 ∧ Nat.card (stabilizer A y) = 9) ∨
      (Nat.card (orbit A y) = 27 ∧ Nat.card (stabilizer A y) = 3) := by
    let f (z : orbit A y) : orbit P.toSubgroup y.val :=
      ⟨z.val.val, by obtain ⟨a, ha⟩ := z.property; exact ⟨m a, congrArg Subtype.val ha⟩⟩
    have hi : Function.Injective f := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : orbit P.toSubgroup y.val => z.val) h))
    have hs : Function.Surjective f := by
      rintro ⟨z, p, rfl⟩
      refine ⟨⟨m.symm p • y, ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
      change ((m (m.symm p) : P) : G) • y.val = (p : G) • y.val
      rw [m.apply_symm_apply]
    have horb := Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
    have hprod := Nat.card_congr (orbitProdStabilizerEquivGroup A y)
    rw [Nat.card_prod, Nat.card_congr m.toEquiv, order2268_sylow_three_card hG] at hprod
    rcases (order2268_suborbit hG P y.val y.property.symm).2 with hh | hh
    · have he := horb.trans hh.1
      exact Or.inl ⟨he, by rw [he] at hprod; omega⟩
    · have he := horb.trans hh.1
      exact Or.inr ⟨he, by rw [he] at hprod; omega⟩
  obtain ⟨d, e, he⟩ := existsCosetEquiv hY hO
  refine ⟨d, e.optionCongr.trans (Equiv.optionSubtypeNe P), rfl, fun a x => ?_⟩
  cases x with
  | none => exact (hfix a).symm
  | some x => exact congrArg Subtype.val (he a x)

end Order2268CosetData
end Erdos1160

/-- info: 'Erdos1160.Order2268CosetData.exists_sylow_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order2268CosetData.exists_sylow_equiv
