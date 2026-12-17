module

public import Erdos1160.HigmanSimsDefiningPairs
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.StdBasis

/-!
# Pooling the defining pairs of a Sims flag

The basis is indexed by the generator and the position in its bracket block.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Submodule
open scoped BigOperators

local notation "𝔽₂" => ZMod 2

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]

/-- A defining pair index consists of the later generator and the pivot in its block. -/
abbrev SimsDefiningIndex (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) :=
  Σ i : Fin l.length, Fin (Module.finrank 𝔽₂ (SimsBracketBlock β l i.val))

/-- The selected bracket before passage to its successive quotient. -/
def simsDefiningBracket (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V)
    (piv : ∀ i : Fin l.length, Fin (Module.finrank 𝔽₂ (SimsBracketBlock β l i.val)) ↪ Fin i.val)
    (p : SimsDefiningIndex β l) : W :=
  (simsBracketLift β l p.1 (piv p.1 p.2)).val

theorem card_simsDefiningIndex [FiniteDimensional 𝔽₂ W]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) :
    Fintype.card (SimsDefiningIndex β l) =
      Module.finrank 𝔽₂ (simsBracketPrefix β l l.length) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin, finrank_simsBracketBlock]
  let d (n : ℕ) := Module.finrank 𝔽₂ (simsBracketPrefix β l n)
  change (∑ i : Fin l.length, (d (i.val + 1) - d i.val)) = d l.length
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => d (i + 1) - d i)]
  have hs : ∀ n ≤ l.length, (∑ i ∈ Finset.range n, (d (i + 1) - d i)) = d n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      change 0 = Module.finrank 𝔽₂ (simsBracketPrefix β l 0)
      rw [simsBracketPrefix_zero, finrank_bot]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
      have hle : d n ≤ d (n + 1) :=
        finrank_mono (simsBracketPrefix_le_succ β l ⟨n, hn⟩)
      omega
  exact hs _ le_rfl

private theorem simsDefiningSpan_step [FiniteDimensional 𝔽₂ W]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) (i : Fin l.length)
    (piv : ∀ k : Fin l.length, Fin (Module.finrank 𝔽₂ (SimsBracketBlock β l k.val)) ↪ Fin k.val)
    (A : SimsBracketBlock β l i.val ≃ₗ[𝔽₂]
      (Fin (Module.finrank 𝔽₂ (SimsBracketBlock β l i.val)) → 𝔽₂))
    (hA : ∀ j, A (simsBlockVector β l i (piv i j)) = Pi.single j 1)
    (hstep : simsBracketPrefix β l i.val ≤ span 𝔽₂ (Set.range (simsDefiningBracket β l piv))) :
    simsBracketPrefix β l (i.val + 1) ≤ span 𝔽₂ (Set.range (simsDefiningBracket β l piv)) := by
  let N := simsBracketPrefix β l (i.val + 1)
  let P := simsBracketPrefix β l i.val
  let D := simsBracketDenominator β l i.val
  let v := fun j => simsBracketLift β l i (piv i j)
  let R := span 𝔽₂ (Set.range v)
  have hQ : R.map D.mkQ = ⊤ := by
    apply map_injective_of_injective A.injective
    change (R.map D.mkQ).map A.toLinearMap = (⊤ : Submodule 𝔽₂ _).map A.toLinearMap
    have hf : (fun j => A.toLinearMap (D.mkQ (v j))) = fun j => Pi.single j 1 :=
      funext hA
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr A.surjective,
      show R = span 𝔽₂ (Set.range v) from rfl, map_span, map_span,
      ← Set.range_comp', ← Set.range_comp', hf]
    let J := Fin (Module.finrank 𝔽₂ (SimsBracketBlock β l i.val))
    let B : Module.Basis J 𝔽₂ (J → 𝔽₂) := Pi.basisFun 𝔽₂ J
    have hb : (fun j : J => Pi.single j (1 : 𝔽₂)) = B := funext fun j =>
      (Pi.basisFun_apply 𝔽₂ J j).symm
    rw [hb, B.span_eq]
  have hPR : P ⊔ R.map N.subtype = N := by
    have hDR := (map_mkQ_eq_top D R).mp hQ
    have he := congrArg (map N.subtype) hDR
    rw [Submodule.map_sup, Submodule.map_top, range_subtype] at he
    change (P.comap N.subtype).map N.subtype ⊔ R.map N.subtype = N at he
    rwa [map_comap_subtype, inf_of_le_right (simsBracketPrefix_le_succ β l i)] at he
  change N ≤ _
  rw [← hPR, sup_le_iff]
  refine ⟨hstep, ?_⟩
  change (span 𝔽₂ (Set.range v)).map N.subtype ≤ _
  rw [map_span, span_le, ← Set.range_comp']
  rintro _ ⟨j, rfl⟩
  exact subset_span ⟨⟨i, j⟩, rfl⟩

/-- The defining pairs from the successive quotients give a basis of the whole
leading bracket span when the core spans the target. -/
theorem exists_simsLeadingBasis [FiniteDimensional 𝔽₂ W]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (hβ : ∀ x, β x x = 0)
    (l : List V) (hFull : simsBracketPrefix β l l.length = ⊤) :
    ∃ (piv : ∀ i : Fin l.length,
        Fin (Module.finrank 𝔽₂ (SimsBracketBlock β l i.val)) ↪ Fin i.val)
      (B : Module.Basis (SimsDefiningIndex β l) 𝔽₂ W),
      ∀ p, B p = simsDefiningBracket β l piv p := by
  classical
  choose piv A hA using fun i : Fin l.length => exists_simsBlockPivots β hβ l i
  have hs : ∀ n ≤ l.length,
      simsBracketPrefix β l n ≤ span 𝔽₂ (Set.range (simsDefiningBracket β l piv)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      exact simsDefiningSpan_step β l ⟨n, hn⟩ piv (A ⟨n, hn⟩) (hA ⟨n, hn⟩)
        (ih (Nat.le_of_succ_le hn))
  have hspan := hs _ le_rfl
  rw [hFull] at hspan
  have hcard := card_simsDefiningIndex β l
  rw [hFull, finrank_top] at hcard
  let B := basisOfTopLeSpanOfCardEqFinrank (simsDefiningBracket β l piv) hspan hcard
  exact ⟨piv, B, fun p => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) p⟩

private theorem simsBracketDimension_mono [FiniteDimensional 𝔽₂ W]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) :
    Monotone (fun n => Module.finrank 𝔽₂ (simsBracketPrefix β l n)) := by
  intro i j hij
  have hspan : simsPrefix 𝔽₂ l i ≤ simsPrefix 𝔽₂ l j := by
    apply span_mono
    intro x hx
    exact List.mem_reverse.mpr
      (List.take_subset_take_left l.reverse hij (List.mem_reverse.mp hx))
  exact finrank_mono (map₂_le_map₂ hspan hspan)

/-- Flatten the defining pairs in increasing block order, with the prescribed
offset `dᵢ` for the block of the zero-based core generator `i`. -/
theorem exists_simsDefiningOrder [FiniteDimensional 𝔽₂ W]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (l : List V) :
    let d (n : ℕ) := Module.finrank 𝔽₂ (simsBracketPrefix β l n)
    ∃ e : SimsDefiningIndex β l ≃ Fin (d l.length), ∀ p, (e p).val = d p.1.val + p.2.val := by
  let d (n : ℕ) := Module.finrank 𝔽₂ (simsBracketPrefix β l n)
  have hm : Monotone d := simsBracketDimension_mono β l
  have htop (p : SimsDefiningIndex β l) : d p.1.val + p.2.val < d (p.1.val + 1) := by
    have hj : p.2.val < d (p.1.val + 1) - d p.1.val :=
      p.2.isLt.trans_le (finrank_simsBracketBlock β l p.1).le
    omega
  let f (p : SimsDefiningIndex β l) : Fin (d l.length) :=
    ⟨d p.1.val + p.2.val, (htop p).trans_le (hm p.1.isLt)⟩
  have hf : Function.Injective f := by
    intro p q he
    have hval : d p.1.val + p.2.val = d q.1.val + q.2.val := congrArg Fin.val he
    have hnot (p q : SimsDefiningIndex β l) (h : p.1.val < q.1.val) :
        d p.1.val + p.2.val < d q.1.val + q.2.val :=
      (htop p).trans_le ((hm h).trans (Nat.le_add_right _ _))
    have hfirst : p.1 = q.1 := Fin.ext (le_antisymm
      (le_of_not_gt fun h => (hnot q p h).ne hval.symm)
      (le_of_not_gt fun h => (hnot p q h).ne hval))
    rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    dsimp at hfirst
    subst j
    have hab : a = b := Fin.ext (Nat.add_left_cancel hval)
    exact congrArg (Sigma.mk i) hab
  have hc : Fintype.card (SimsDefiningIndex β l) = Fintype.card (Fin (d l.length)) := by
    rw [Fintype.card_fin, card_simsDefiningIndex]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hc⟩),
    fun _ => rfl⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_simsLeadingBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsLeadingBasis

/-- info: 'Erdos1160.Higman.exists_simsDefiningOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsDefiningOrder
