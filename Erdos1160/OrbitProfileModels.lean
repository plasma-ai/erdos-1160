module

public import Erdos1160.OrbitProfileWords
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Finite

/-! # Permutation actions counted by orbit stabilizers -/

@[expose] public section

open Subgroup MulAction Finset

namespace Erdos1160

abbrev OrbitProfileSpace {A ι : Type} [Group A] (K : ι → Subgroup A) (l : List ι) :=
  Σ i : Fin l.length, A ⧸ K (l.get i)

/-- Each orbit is recorded using a representative whose stabilizer belongs to the catalogue. -/
theorem exists_orbitProfileModel {A X ι : Type} [Group A] [Finite A] [Finite X]
    [MulAction A X] [Fintype ι] [DecidableEq ι] (K : ι → Subgroup A) (w : ι → ℕ)
    {b n : ℕ} (hb : 0 < b) (hw : ∀ i, 0 < w i) (hX : Nat.card X = b * n)
    (hcover : ∀ x : X, ∃ y ∈ orbit A x, ∃ i, K i = stabilizer A y ∧ (K i).index = b * w i) :
    ∃ l ∈ orbitProfileWords w n n, ∃ e : OrbitProfileSpace K l ≃ X,
      ∀ (a : A) (i : Fin l.length) (q : A ⧸ K (l.get i)), e ⟨i,a • q⟩ = a • e ⟨i,q⟩ := by
  classical
  let Ω := orbitRel.Quotient A X
  let : Fintype Ω := Fintype.ofFinite _
  have hrep (o : Ω) : ∃ y : X, Quotient.mk'' y = o ∧
      ∃ i, K i = stabilizer A y ∧ (K i).index = b * w i := by
    obtain ⟨y,⟨a,ha⟩,i,hi,hw'⟩ := hcover o.out
    refine ⟨y,?_,i,hi,hw'⟩
    rw [← ha]
    exact (orbitRel.Quotient.quotient_smul_eq (g := a) (a := o.out)).trans (Quotient.out_eq' _)
  let x (o : Ω) := (hrep o).choose
  have hx (o : Ω) : Quotient.mk'' (x o) = o := (hrep o).choose_spec.1
  let t (o : Ω) := (hrep o).choose_spec.2.choose
  have ht (o : Ω) : K (t o) = stabilizer A (x o) := (hrep o).choose_spec.2.choose_spec.1
  have hi (o : Ω) : (K (t o)).index = b * w (t o) := (hrep o).choose_spec.2.choose_spec.2
  let f := Fintype.equivFin Ω
  let l := List.ofFn fun i => t (f.symm i)
  have hl : l.length = Fintype.card Ω := List.length_ofFn
  let v := (finCongr hl).trans f.symm
  have hv (i : Fin l.length) : l.get i = t (v i) := by simp [l,v]; rfl
  let E := selfEquivSigmaOrbitsQuotientStabilizer' A X hx
  have hK (i : Fin l.length) : K (l.get i) = stabilizer A (x (v i)) := (congrArg K (hv i)).trans (ht _)
  let eqv (H M : Subgroup A) (he : H = M) : (A ⧸ H) ≃ (A ⧸ M) := he ▸ Equiv.refl _
  have sm (H M : Subgroup A) (he : H = M) (a : A) (q : A ⧸ H) :
      eqv H M he (a • q) = a • eqv H M he q := by subst M; rfl
  let e := (Equiv.sigmaCongr v (fun i => eqv _ _ (hK i))).trans E.symm
  have hcard := Nat.card_congr E
  let (o : Ω) : Fintype (A ⧸ stabilizer A (x o)) := Fintype.ofFinite _
  change Nat.card X = Nat.card (Σ o : Ω, A ⧸ stabilizer A (x o)) at hcard
  rw [Nat.card_sigma] at hcard
  simp_rw [← Subgroup.index_eq_card, ← ht, hi] at hcard
  rw [← mul_sum,hX] at hcard
  have hsum : n = ∑ o : Ω, w (t o) := Nat.eq_of_mul_eq_mul_left hb hcard
  have htotal : (l.map w).sum = n := by
    rw [hsum]
    simpa [l,List.map_ofFn,List.sum_ofFn,Function.comp_def] using (f.symm.sum_comp (fun o => w (t o)))
  have hlen : l.length ≤ (l.map w).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; have := hw i; omega
  refine ⟨l,htotal ▸ mem_orbitProfileWords hw l hlen,e,?_⟩
  intro a i q
  change ofQuotientStabilizer A (x (v i)) (eqv _ _ (hK i) (a • q)) =
    a • ofQuotientStabilizer A (x (v i)) (eqv _ _ (hK i) q)
  rw [sm,ofQuotientStabilizer_smul]

end Erdos1160
