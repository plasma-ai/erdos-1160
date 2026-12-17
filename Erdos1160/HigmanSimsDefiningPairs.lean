module

public import Erdos1160.HigmanSimsFlag
public import Erdos1160.BinarySpanningPivots
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Defining pairs of the successive Sims bracket spans
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Submodule

local notation "𝔽₂" => ZMod 2

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]

/-- The first `i` core generators give the initial bracket span in the second layer. -/
def simsBracketPrefix (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) (i : ℕ) : Submodule 𝔽₂ W :=
  map₂ β (simsPrefix 𝔽₂ l i) (simsPrefix 𝔽₂ l i)

/-- The denominator for the new bracket coordinates at generator `i`. -/
def simsBracketDenominator (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) (i : ℕ) :
    Submodule 𝔽₂ (simsBracketPrefix β l (i + 1)) :=
  (simsBracketPrefix β l i).comap (simsBracketPrefix β l (i + 1)).subtype

/-- The quotient in which the defining brackets of generator `i` are selected. -/
abbrev SimsBracketBlock (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) (i : ℕ) :=
  (simsBracketPrefix β l (i + 1)) ⧸ simsBracketDenominator β l i

/-- The unprojected bracket in the new bracket span. -/
def simsBracketLift (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V)
    (i : Fin l.length) (j : Fin i.val) : simsBracketPrefix β l (i.val + 1) :=
  ⟨β (simsGenerator l (Fin.castLE i.isLt.le j)) (simsGenerator l i),
    apply_mem_map₂ β (simsGenerator_mem_prefix l _ (Nat.lt_succ_of_lt j.isLt))
      (simsGenerator_mem_prefix l i (Nat.lt_succ_self _))⟩

/-- The projected actual bracket for the pair `(j,i)`, where `j < i`. -/
def simsBlockVector (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V)
    (i : Fin l.length) (j : Fin i.val) : SimsBracketBlock β l i.val :=
  (simsBracketDenominator β l i.val).mkQ (simsBracketLift β l i j)

theorem simsPrefix_eq_span (l : List V) (i : Fin l.length) :
    simsPrefix 𝔽₂ l i.val =
      span 𝔽₂ (Set.range fun j : Fin i.val => simsGenerator l (Fin.castLE i.isLt.le j)) := by
  change span 𝔽₂ {x | x ∈ (l.reverse.take i.val).reverse} = _
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_reverse, List.mem_take_iff_getElem, Set.mem_range]
  exact ⟨fun ⟨j, hj, he⟩ => ⟨⟨j, (Nat.lt_min.mp hj).1⟩, he⟩,
    fun ⟨j, hj⟩ => ⟨j.val, Nat.lt_min.mpr ⟨j.isLt, by simpa using j.isLt.trans i.isLt⟩, hj⟩⟩

/-- The projected brackets with the new generator span the whole successive quotient. -/
theorem simsBlockVector_span_eq_top (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (hβ : ∀ x, β x x = 0)
    (l : List V) (i : Fin l.length) :
    span 𝔽₂ (Set.range (simsBlockVector β l i)) = ⊤ := by
  let N := simsBracketPrefix β l (i.val + 1)
  let P := simsBracketPrefix β l i.val
  let R := span 𝔽₂ (Set.range (simsBracketLift β l i))
  let D := simsBracketDenominator β l i.val
  let E := (simsPrefix 𝔽₂ l i.val).map (β.flip (simsGenerator l i))
  have hN : N = P ⊔ E := by
    simp only [N, P, E, simsBracketPrefix, simsPrefix_succ l i,
      simsBracketSpan_sup_singleton β hβ]
  have hE : R.map N.subtype = E := by
    change (span 𝔽₂ (Set.range (simsBracketLift β l i))).map N.subtype =
      (simsPrefix 𝔽₂ l i.val).map (β.flip (simsGenerator l i))
    rw [simsPrefix_eq_span, map_span, map_span, ← Set.range_comp', ← Set.range_comp']
    rfl
  have hDR : D ⊔ R = ⊤ := by
    apply map_injective_of_injective N.subtype_injective
    rw [Submodule.map_sup, hE, Submodule.map_top, range_subtype]
    change (P.comap N.subtype).map N.subtype ⊔ E = N
    rw [map_comap_subtype, inf_of_le_right (hN ▸ le_sup_left)]
    exact hN.symm
  change span 𝔽₂ (Set.range fun j => D.mkQ (simsBracketLift β l i j)) = ⊤
  rw [Set.range_comp', ← map_span, map_mkQ_eq_top]
  exact hDR

/-- Choose distinct defining first indices in a Sims bracket block. In the
resulting quotient coordinates they are the standard basis, in pivot order. -/
theorem exists_simsBlockPivots [FiniteDimensional 𝔽₂ W]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (hβ : ∀ x, β x x = 0) (l : List V) (i : Fin l.length) :
    let m := Module.finrank 𝔽₂ (SimsBracketBlock β l i.val)
    ∃ (piv : Fin m ↪ Fin i.val)
      (A : SimsBracketBlock β l i.val ≃ₗ[𝔽₂] (Fin m → 𝔽₂)),
      ∀ j, A (simsBlockVector β l i (piv j)) = Pi.single j 1 := by
  let m := Module.finrank 𝔽₂ (SimsBracketBlock β l i.val)
  let A := (Module.finBasis 𝔽₂ (SimsBracketBlock β l i.val)).equivFun
  have hA : span 𝔽₂ (Set.range fun j => A (simsBlockVector β l i j)) = ⊤ := by
    change span 𝔽₂ (Set.range fun j => A.toLinearMap (simsBlockVector β l i j)) = ⊤
    rw [Set.range_comp', ← map_span, simsBlockVector_span_eq_top β hβ, Submodule.map_top,
      LinearMap.range_eq_top.mpr A.surjective]
  obtain ⟨piv, B, hB⟩ := exists_binary_spanning_pivots _ hA
  exact ⟨piv, A.trans B, hB⟩

theorem simsBracketPrefix_le_succ (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V)
    (i : Fin l.length) :
    simsBracketPrefix β l i.val ≤ simsBracketPrefix β l (i.val + 1) := by
  unfold simsBracketPrefix
  rw [simsPrefix_succ l i]
  exact map₂_le_map₂ le_sup_left le_sup_left

/-- The Sims condition says that every noninitial quotient is nonzero. -/
theorem SimsFlag.bracketPrefix_lt_succ {β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W} {l : List V}
    (flag : SimsFlag β l) (i : Fin l.length) (hi : 0 < i.val) :
    simsBracketPrefix β l i.val < simsBracketPrefix β l (i.val + 1) := by
  obtain ⟨j, hj⟩ := flag.exists_increment_pair i hi
  exact lt_of_le_not_ge (simsBracketPrefix_le_succ β l i) fun h =>
    hj (h (simsBracketLift β l i j).property)

@[simp] theorem simsBracketPrefix_zero (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) :
    simsBracketPrefix β l 0 = ⊥ := by
  simp [simsBracketPrefix]

theorem simsBracketPrefix_one (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (hβ : ∀ x, β x x = 0)
    (l : List V) : simsBracketPrefix β l 1 = ⊥ := by
  by_cases hl : 0 < l.length
  · let i : Fin l.length := ⟨0, hl⟩
    have hp : simsPrefix 𝔽₂ l 1 = span 𝔽₂ {simsGenerator l i} := by
      simpa [i] using (simsPrefix_succ l i)
    simp [simsBracketPrefix, hp, map₂_span_singleton_eq_map, map_span, Set.image_singleton, hβ]
  · have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hl)
    simp [simsBracketPrefix, simsPrefix, he]

/-- The number of defining commutators in the block is the exact rank increment. -/
theorem finrank_simsBracketBlock [FiniteDimensional 𝔽₂ W]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) (i : Fin l.length) :
    Module.finrank 𝔽₂ (SimsBracketBlock β l i.val) =
      Module.finrank 𝔽₂ (simsBracketPrefix β l (i.val + 1)) -
        Module.finrank 𝔽₂ (simsBracketPrefix β l i.val) := by
  let N := simsBracketPrefix β l (i.val + 1)
  let P := simsBracketPrefix β l i.val
  let D := simsBracketDenominator β l i.val
  have he : D.map N.subtype = P := by
    change (P.comap N.subtype).map N.subtype = P
    rw [map_comap_subtype, inf_of_le_right (simsBracketPrefix_le_succ β l i)]
  have hd := (equivMapOfInjective N.subtype N.subtype_injective D).finrank_eq
  rw [he] at hd
  change Module.finrank 𝔽₂ D = Module.finrank 𝔽₂ P at hd
  have hq := D.finrank_quotient_add_finrank
  change Module.finrank 𝔽₂ (N ⧸ D) + Module.finrank 𝔽₂ D = Module.finrank 𝔽₂ N at hq
  change Module.finrank 𝔽₂ (N ⧸ D) = Module.finrank 𝔽₂ N - Module.finrank 𝔽₂ P
  omega

/-- There are at most `i` defining pairs at generator `i`. -/
theorem simsBracketBlock_finrank_le [FiniteDimensional 𝔽₂ W]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (hβ : ∀ x, β x x = 0) (l : List V)
    (i : Fin l.length) : Module.finrank 𝔽₂ (SimsBracketBlock β l i.val) ≤ i.val := by
  obtain ⟨piv, _, _⟩ := exists_simsBlockPivots β hβ l i
  simpa using Fintype.card_le_of_injective piv piv.injective

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_simsBlockPivots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsBlockPivots

/-- info: 'Erdos1160.Higman.SimsFlag.bracketPrefix_lt_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsFlag.bracketPrefix_lt_succ

/-- info: 'Erdos1160.Higman.finrank_simsBracketBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_simsBracketBlock
