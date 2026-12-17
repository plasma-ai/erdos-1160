module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.Ring

/-!
# Counting leading alternating tables with independent decomposable rows
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2

/-- Strict pairs index the independent entries of an alternating matrix. -/
abbrev SimsLeadingPair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- The strict entries of one scalar alternating form. -/
abbrev SimsLeadingForm (d : ℕ) := SimsLeadingPair d → 𝔽₂

/-- One scalar alternating form for each target coordinate. -/
abbrev SimsLeadingMatrix (d r : ℕ) := Matrix (Fin r) (SimsLeadingPair d) 𝔽₂

/-- The alternating form given by a wedge of two coordinate covectors. -/
def simsLeadingWedge {d : ℕ} (u v : Fin d → 𝔽₂) : SimsLeadingForm d :=
  fun p => u p.val.1 * v p.val.2 - u p.val.2 * v p.val.1

/-- The span of the coordinate forms of the leading map. -/
def simsLeadingRowSpan {d r : ℕ} (A : SimsLeadingMatrix d r) : Submodule 𝔽₂ (SimsLeadingForm d) :=
  Submodule.span 𝔽₂ (Set.range A)

/-- The coordinate forms span at least q independent decomposable forms. -/
def HasSimsDecomposableLeadingSpan {d r : ℕ} (A : SimsLeadingMatrix d r) (q : ℕ) : Prop :=
  ∃ (u v : Fin q → Fin d → 𝔽₂),
    (∀ j, simsLeadingWedge (u j) (v j) ∈ simsLeadingRowSpan A) ∧
    LinearIndependent 𝔽₂ (fun j => simsLeadingWedge (u j) (v j))

/-- Record row coordinates, the pairs of covectors for the distinguished
forms, and a list of remaining forms. -/
abbrev SimsDecomposableLeadingCode (d r q : ℕ) :=
  (Fin r → Fin q ⊕ Fin (r - q) → 𝔽₂) ×
    (Fin q → (Fin d → 𝔽₂) × (Fin d → 𝔽₂)) ×
    (Fin (r - q) → SimsLeadingForm d)

/-- Read the alternating rows by combining the recorded forms. -/
def simsDecomposableLeadingDecode {d r q : ℕ} (c : SimsDecomposableLeadingCode d r q) :
    SimsLeadingMatrix d r :=
  fun i => ∑ j : Fin q ⊕ Fin (r - q),
    c.1 i j • Sum.elim (fun k => simsLeadingWedge (c.2.1 k).1 (c.2.1 k).2) c.2.2 j

/-- Extend the distinguished forms to a basis of the row span and pad
unused columns with zero. This also covers matrices of deficient row rank. -/
theorem exists_simsDecomposableLeadingCode {d r q : ℕ} {A : SimsLeadingMatrix d r}
    (hA : HasSimsDecomposableLeadingSpan A q) :
    q ≤ r ∧ ∃ c : SimsDecomposableLeadingCode d r q, simsDecomposableLeadingDecode c = A := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, v, hmem, hind⟩ := hA
  let S := simsLeadingRowSpan A
  let : Module 𝔽₂ S := S.module
  let x (j : Fin q) : S := ⟨simsLeadingWedge (u j) (v j), hmem j⟩
  have hx : LinearIndependent 𝔽₂ x := hind.codRestrict S hmem
  let J := Module.Basis.sumExtendIndex hx
  let B : Module.Basis (Fin q ⊕ J) 𝔽₂ S := Module.Basis.sumExtend hx
  let : Finite (Fin q ⊕ J) := Module.Finite.finite_basis B
  let : Finite J := Finite.of_injective (Sum.inr : J → Fin q ⊕ J) Sum.inr_injective
  let : Fintype J := Fintype.ofFinite J
  let row (i : Fin r) : S := ⟨A i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hspan : Submodule.span 𝔽₂ (Set.range row) = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp']
    rfl
  have hdim := finrank_le_of_span_eq_top hspan
  have hcard : q + Fintype.card J ≤ r := by
    simpa only [Module.finrank_eq_card_basis B, Fintype.card_sum, Fintype.card_fin] using hdim
  have hqr : q ≤ r := by omega
  let e : J ↪ Fin (r - q) := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb (by omega))
  let g : Fin q ⊕ J ↪ Fin q ⊕ Fin (r - q) := (Function.Embedding.refl _).sumMap e
  let coeff (i : Fin r) := Function.extend g (B.repr (row i)) (fun _ => 0)
  let extra := Function.extend e (fun j : J => (B (Sum.inr j) : SimsLeadingForm d)) (fun _ => 0)
  refine ⟨hqr, ⟨(coeff, fun j => (u j, v j), extra), ?_⟩⟩
  funext i
  let form := Sum.elim (fun k => simsLeadingWedge (u k) (v k)) extra
  let term (j : Fin q ⊕ J) := B.repr (row i) j • (B j : SimsLeadingForm d)
  change (∑ k, coeff i k • form k) = A i
  have hf (k : Fin q ⊕ Fin (r - q)) :
      coeff i k • form k = Function.extend g term (fun _ => 0) k := by
    change Function.extend g (B.repr (row i)) (fun _ => 0) k • form k = _
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hk
      rw [g.injective.extend_apply, g.injective.extend_apply]
      change B.repr (row i) j • form (g j) = B.repr (row i) j • (B j : SimsLeadingForm d)
      congr 1
      cases j with
      | inl j =>
        change simsLeadingWedge (u j) (v j) = (B (Sum.inl j) : SimsLeadingForm d)
        have hB : B (Sum.inl j) = x j := by
          change Module.Basis.sumExtend hx (Sum.inl j) = x j
          simp [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
          rfl
        rw [hB]
      | inr j =>
        change extra (e j) = (B (Sum.inr j) : SimsLeadingForm d)
        exact e.injective.extend_apply (fun k => (B (Sum.inr k) : SimsLeadingForm d)) (fun _ => 0) j
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk, zero_smul]
  calc
    _ = ∑ k, Function.extend g term (fun _ => 0) k :=
      Finset.sum_congr rfl fun k _ => hf k
    _ = ∑ j, term j :=
      Finset.sum_extend_zero_of_injective term g.injective (fun _ => Finset.mem_univ _)
    _ = _ := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply, row, term] using
        congrArg S.subtype (B.sum_repr (row i))

/-- The three code factors spend r squared bits on the row coordinates,
two covectors for each chosen form, and a strict-pair table for each remaining form. -/
theorem card_simsDecomposableLeadingCode {d r q : ℕ} (hqr : q ≤ r) :
    Nat.card (SimsDecomposableLeadingCode d r q) = 2 ^ (r ^ 2 + 2 * d * q + (r - q) * d.choose 2) := by
  classical
  have hp : Nat.card (SimsLeadingPair d) = d.choose 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  simp only [SimsDecomposableLeadingCode, SimsLeadingForm, Nat.card_prod, Nat.card_fun,
    Nat.card_sum, Nat.card_fin, Nat.card_zmod, hp, Nat.add_sub_of_le hqr, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- Count all leading alternating matrices with the specified independent
decomposable forms in their row span. -/
theorem card_simsDecomposableLeadingMatrices_le (d r q : ℕ) :
    Nat.card {A : SimsLeadingMatrix d r // HasSimsDecomposableLeadingSpan A q} ≤
      2 ^ (r ^ 2 + 2 * d * q + (r - q) * d.choose 2) := by
  classical
  let M := {A : SimsLeadingMatrix d r // HasSimsDecomposableLeadingSpan A q}
  by_cases hqr : q ≤ r
  · let decode : SimsDecomposableLeadingCode d r q → SimsLeadingMatrix d r := simsDecomposableLeadingDecode
    let embed (A : M) : Set.range decode :=
      ⟨A.val, (exists_simsDecomposableLeadingCode A.property).2⟩
    have hinj : Function.Injective embed := by
      intro x y h
      exact Subtype.ext (congrArg (fun y : Set.range decode => y.val) h)
    calc
      Nat.card M ≤ Nat.card (Set.range decode) := Nat.card_le_card_of_injective embed hinj
      _ ≤ Nat.card (SimsDecomposableLeadingCode d r q) := Finite.card_range_le decode
      _ = _ := card_simsDecomposableLeadingCode hqr
  · have hempty : IsEmpty M := ⟨fun A => hqr (exists_simsDecomposableLeadingCode A.property).1⟩
    change Nat.card M ≤ _
    rw [@Nat.card_of_isEmpty _ hempty]
    exact Nat.zero_le _

end Erdos1160.Higman
