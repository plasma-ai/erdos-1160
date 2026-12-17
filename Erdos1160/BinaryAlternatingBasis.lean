module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

@[expose] public section

open LinearMap (BilinForm)

namespace Erdos1160

/-- The coefficient of an alternating form with `r` symplectic pairs followed
by a radical basis. Adjacent indices in each pair have coefficient one. -/
def binaryAlternatingEntry (r i j : ℕ) : ZMod 2 :=
  if i / 2 = j / 2 ∧ i ≠ j ∧ i / 2 < r then 1 else 0

private theorem binaryAlternatingEntry_shift (r i j : ℕ) :
    binaryAlternatingEntry (r + 1) (2 + i) (2 + j) = binaryAlternatingEntry r i j := by
  unfold binaryAlternatingEntry
  have h : ((2 + i) / 2 = (2 + j) / 2 ∧ 2 + i ≠ 2 + j ∧ (2 + i) / 2 < r + 1) ↔
      (i / 2 = j / 2 ∧ i ≠ j ∧ i / 2 < r) := by omega
  simp only [h]

private theorem binaryAlternatingEntry_of_split {r i j : ℕ}
    (h : i < 2 ∧ 2 ≤ j ∨ j < 2 ∧ 2 ≤ i) :
    binaryAlternatingEntry r i j = 0 := by
  unfold binaryAlternatingEntry
  apply ite_eq_right
  omega

universe u

private theorem binaryAlternatingPlane {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] {B : BilinForm (ZMod 2) V} (hAlt : B.IsAlt) {x y : V}
    (hxy : B x y = 1) :
    let P := Submodule.span (ZMod 2) (Set.range ![x, y])
    ∃ b : Module.Basis (Fin 2) (ZMod 2) P,
      (∀ i, (b i : V) = ![x, y] i) ∧ IsCompl P (B.orthogonal P) := by
  let P := Submodule.span (ZMod 2) (Set.range ![x, y])
  have hyx : B y x = 1 := by rw [← hAlt.neg_eq x y, hxy]; decide
  have hli : LinearIndependent (ZMod 2) ![x, y] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b h
    exact ⟨by simpa only [BilinForm.add_left, BilinForm.smul_left, BilinForm.zero_left,
      hxy, hAlt.self_eq_zero y, mul_one, mul_zero, add_zero] using congrArg (fun z => B z y) h,
      by simpa only [BilinForm.add_right, BilinForm.smul_right, BilinForm.zero_right,
      hxy, hAlt.self_eq_zero x, mul_one, mul_zero, zero_add] using congrArg (B x) h⟩
  refine ⟨Module.Basis.span hli, fun i => by simp only [Module.Basis.span_apply, Subtype.coe_mk], ?_⟩
  refine (BilinForm.isCompl_orthogonal_iff_disjoint hAlt.isRefl).mpr ?_
  rw [Submodule.disjoint_def]
  have hxP : x ∈ P := Submodule.subset_span ⟨0, rfl⟩
  have hyP : y ∈ P := Submodule.subset_span ⟨1, rfl⟩
  intro z hz horth
  change z ∈ Submodule.span (ZMod 2) (Set.range ![x, y]) at hz
  rw [Matrix.range_cons_cons_empty] at hz
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
  have ha : a = 0 := by
    simpa only [BilinForm.add_right, BilinForm.smul_right, hyx, hAlt.self_eq_zero y,
      mul_one, mul_zero, add_zero] using BilinForm.mem_orthogonal_iff.mp horth y hyP
  have hb : b = 0 := by
    simpa only [BilinForm.add_right, BilinForm.smul_right, hxy, hAlt.self_eq_zero x,
      mul_one, mul_zero, zero_add] using BilinForm.mem_orthogonal_iff.mp horth x hxP
  simp [ha, hb]

/-- An alternating bilinear form over the binary field has a basis of symplectic
pairs and radical vectors. The number of pairs determines its table in that basis. -/
theorem exists_binaryAlternatingBasis (d : ℕ) {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (hd : Module.finrank (ZMod 2) V = d)
    (B : BilinForm (ZMod 2) V) (hAlt : B.IsAlt) :
    ∃ r : ℕ, 2 * r ≤ d ∧ ∃ b : Module.Basis (Fin d) (ZMod 2) V,
      ∀ i j : Fin d, B (b i) (b j) = binaryAlternatingEntry r i.val j.val := by
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    classical
    by_cases hzero : B = 0
    · refine ⟨0, by simp, Module.finBasisOfFinrankEq (ZMod 2) V hd, ?_⟩
      simp [hzero, binaryAlternatingEntry]
    have hne : ∃ x y : V, B x y = 1 := by
      by_contra! h
      apply hzero
      ext x y
      exact ((show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (B x y)).resolve_right (h x y)
    obtain ⟨x, y, hxy⟩ := hne
    have hyx : B y x = 1 := by rw [← hAlt.neg_eq x y, hxy]; decide
    let P := Submodule.span (ZMod 2) (Set.range ![x, y])
    let Q := B.orthogonal P
    obtain ⟨bp, hbp, hcompl⟩ := binaryAlternatingPlane hAlt hxy
    change Module.Basis (Fin 2) (ZMod 2) P at bp
    change IsCompl P Q at hcompl
    have hP : Module.finrank (ZMod 2) P = 2 := by
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis bp
    let m := Module.finrank (ZMod 2) Q
    have hdim : 2 + m = d := by
      rw [← hP, ← hd]
      exact Submodule.finrank_add_eq_of_isCompl hcompl
    have hm : m < d := by omega
    have hAltQ : (B.restrict Q).IsAlt := fun q => hAlt.self_eq_zero q
    obtain ⟨r, hr, bq, hform⟩ := ih m hm rfl (B.restrict Q) hAltQ
    let e : Fin 2 ⊕ Fin m ≃ Fin d := finSumFinEquiv.trans (finCongr hdim)
    let b := ((bp.prod bq).map (Submodule.prodEquivOfIsCompl P Q hcompl)).reindex e
    have hbl (i : Fin 2) : b (e (.inl i)) = ![x, y] i := by
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
        Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
      exact hbp i
    have hbr (i : Fin m) : b (e (.inr i)) = (bq i : V) := by
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inr_fst,
        Module.Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
    have hel (i : Fin 2) : (e (.inl i)).val = i.val := by simp [e]
    have her (i : Fin m) : (e (.inr i)).val = 2 + i.val := by simp [e]
    have hleft (i : Fin 2) : ![x, y] i ∈ P := Submodule.subset_span ⟨i, rfl⟩
    refine ⟨r + 1, by omega, b, ?_⟩
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j
    · rw [hbl, hbl, hel, hel]
      fin_cases i <;> fin_cases j <;> simp [hxy, hyx, hAlt.self_eq_zero, binaryAlternatingEntry]
    · rw [hbl, hbr, hel, her, binaryAlternatingEntry_of_split (Or.inl ⟨i.isLt, by omega⟩)]
      exact BilinForm.mem_orthogonal_iff.mp (bq j).property _ (hleft i)
    · rw [hbr, hbl, her, hel, binaryAlternatingEntry_of_split (Or.inr ⟨j.isLt, by omega⟩)]
      exact (hAlt.eq_iff).mpr (BilinForm.mem_orthogonal_iff.mp (bq i).property _ (hleft j))
    · rw [hbr, hbr, her, her, binaryAlternatingEntry_shift]
      exact hform i j

end Erdos1160

/-- info: 'Erdos1160.exists_binaryAlternatingBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binaryAlternatingBasis
