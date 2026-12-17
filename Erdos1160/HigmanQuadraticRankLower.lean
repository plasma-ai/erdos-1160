module

public import Erdos1160.HigmanQuadraticPolar
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem strict_pair_card_add (t : ℕ) :
    Fintype.card {p : Fin t × Fin t // p.1 < p.2} + t = t * (t + 1) / 2 := by
  let E : {p : Fin t × Fin t // p.1 < p.2} ⊕ Fin t ≃ Idx t :=
    { toFun := Sum.elim (fun p => ⟨p.val, p.property.le⟩) (fun i => ⟨(i, i), le_rfl⟩)
      invFun := fun p => if h : p.val.1 < p.val.2 then .inl ⟨p.val, h⟩ else .inr p.val.1
      left_inv := by
        rintro (p | i)
        · exact dite_eq_left p.property
        · exact dite_eq_right (lt_irrefl i)
      right_inv := fun p => by
        dsimp only
        split
        · rfl
        · rename_i h
          apply Subtype.ext
          exact Prod.ext rfl (le_antisymm p.property (le_of_not_gt h)) }
  simpa only [Fintype.card_sum, Fintype.card_fin, card_idx] using Fintype.card_congr E

private theorem finBasis_subtype_independent {d : ℕ}
    (P : Submodule (ZMod 2) (Fin d → ZMod 2)) :
    LinearIndependent (ZMod 2) (fun i => (Module.finBasis (ZMod 2) P i : Fin d → ZMod 2)) :=
  (Module.finBasis (ZMod 2) P).linearIndependent.map' P.subtype P.ker_subtype

/-- Multiplying fixed vectors by displacement vectors gives a lower bound
for the rank of the lifted displacement, with the overlap accounted for. -/
theorem quadratic_rank_add_intersection_bound {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    let F := (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
    let I := (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).range
    let t := Module.finrank (ZMod 2) (F ⊓ I : Submodule (ZMod 2) (Fin d → ZMod 2))
    Module.finrank (ZMod 2) F * Module.finrank (ZMod 2) I ≤
      Module.finrank (ZMod 2) ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range +
        t * (t + 1) / 2 := by
  classical
  let F := (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
  let I := (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).range
  let T := F ⊓ I
  let R := ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range
  obtain ⟨U, hU⟩ := T.exists_isCompl
  let P := F ⊓ U
  let Q := I ⊓ U
  let t := Module.finrank (ZMod 2) T
  let p := Module.finrank (ZMod 2) P
  let q := Module.finrank (ZMod 2) Q
  change Module.finrank (ZMod 2) F * Module.finrank (ZMod 2) I ≤
    Module.finrank (ZMod 2) R + t * (t + 1) / 2
  have hTF : T ⊔ P = F := by
    change T ⊔ (F ⊓ U) = F
    rw [inf_comm F U, ← sup_inf_assoc_of_le U (show T ≤ F from inf_le_left), hU.sup_eq_top, top_inf_eq]
  have hTI : T ⊔ Q = I := by
    change T ⊔ (I ⊓ U) = I
    rw [inf_comm I U, ← sup_inf_assoc_of_le U (show T ≤ I from inf_le_right), hU.sup_eq_top, top_inf_eq]
  have hTP : Disjoint T P := hU.disjoint.mono_right inf_le_right
  have hTQ : Disjoint T Q := hU.disjoint.mono_right inf_le_right
  have hPQ : Disjoint P Q := disjoint_iff_inf_le.mpr <| le_trans
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right) : P ⊓ Q ≤ T ⊓ U) (disjoint_iff_inf_le.mp hU.disjoint)
  have hf := Submodule.finrank_sup_add_finrank_inf_eq T P
  rw [hTF, hTP.eq_bot, finrank_bot, add_zero] at hf
  have hi := Submodule.finrank_sup_add_finrank_inf_eq T Q
  rw [hTI, hTQ.eq_bot, finrank_bot, add_zero] at hi
  change Module.finrank (ZMod 2) F = t + p at hf
  change Module.finrank (ZMod 2) I = t + q at hi
  let a (i : Fin t) : Fin d → ZMod 2 := Module.finBasis (ZMod 2) T i
  let b (i : Fin p) : Fin d → ZMod 2 := Module.finBasis (ZMod 2) P i
  let c (i : Fin q) : Fin d → ZMod 2 := Module.finBasis (ZMod 2) Q i
  have ha (i : Fin t) : a i ∈ T := (Module.finBasis (ZMod 2) T i).property
  have hb (i : Fin p) : b i ∈ P := (Module.finBasis (ZMod 2) P i).property
  have hc (i : Fin q) : c i ∈ Q := (Module.finBasis (ZMod 2) Q i).property
  let y : Fin t ⊕ (Fin p ⊕ Fin q) → Fin d → ZMod 2 := Sum.elim a (Sum.elim b c)
  have hy : LinearIndependent (ZMod 2) y := by
    apply linearIndependent_sum.mpr
    refine ⟨finBasis_subtype_independent T, ?_, ?_⟩
    · change LinearIndependent (ZMod 2) (Sum.elim b c)
      apply linearIndependent_sum.mpr
      exact ⟨finBasis_subtype_independent P, finBasis_subtype_independent Q,
        hPQ.mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb))
          (Submodule.span_le.mpr (Set.range_subset_iff.mpr hc))⟩
    · refine hU.disjoint.mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr ha))
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_))
      rintro (i | i)
      · exact (hb i).2
      · exact (hc i).2
  let E : Fin t ⊕ (Fin p ⊕ Fin q) ≃ Fin (t + (p + q)) :=
    (Equiv.sumCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans finSumFinEquiv
  let x := y ∘ E.symm
  have hx : LinearIndependent (ZMod 2) x := hy.comp E.symm E.symm.injective
  let J := {z : Fin t × Fin t // z.1 < z.2} ⊕ (Fin t × Fin q) ⊕ (Fin p × Fin t) ⊕ (Fin p × Fin q)
  let pairs : J → (Fin t ⊕ (Fin p ⊕ Fin q)) × (Fin t ⊕ (Fin p ⊕ Fin q)) :=
    Sum.elim (fun z => (.inl z.val.1, .inl z.val.2)) <|
      Sum.elim (fun z => (.inl z.1, .inr (.inr z.2))) <|
        Sum.elim (fun z => (.inl z.2, .inr (.inl z.1))) (fun z => (.inr (.inl z.1), .inr (.inr z.2)))
  have hpairs : Function.Injective pairs := by
    intro j k h
    rcases j with j | j | j | j <;> rcases k with k | k | k | k <;>
      simp only [pairs, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, false_and, and_false] at h ⊢
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext h.1 h.2))
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) (Prod.ext h.1 h.2)
    · exact congrArg (fun z => Sum.inr (Sum.inr (Sum.inl z))) (Prod.ext h.2 h.1)
    · exact congrArg (fun z => Sum.inr (Sum.inr (Sum.inr z))) (Prod.ext h.1 h.2)
  have hpair_lt (j : J) : E (pairs j).1 < E (pairs j).2 := by
    rcases j with j | j | j | j
    · exact j.property
    · change j.1.val < t + (p + j.2.val)
      have hj := j.1.isLt
      omega
    · change j.2.val < t + j.1.val
      have hj := j.2.isLt
      omega
    · change t + j.1.val < t + (p + j.2.val)
      have hj := j.1.isLt
      omega
  let pairIndex (j : J) : {z : Fin (t + (p + q)) × Fin (t + (p + q)) // z.1 < z.2} :=
    ⟨(E (pairs j).1, E (pairs j).2), hpair_lt j⟩
  have hindex : Function.Injective pairIndex := fun j k h => hpairs <|
    Prod.ext (E.injective (congrArg (fun z => z.val.1) h)) (E.injective (congrArg (fun z => z.val.2) h))
  have hprod := (quadraticPolar_linearIndependent hx).comp pairIndex hindex
  have hprod' : LinearIndependent (ZMod 2) (fun j : J => quadraticPolar (y (pairs j).1) (y (pairs j).2)) := by
    change LinearIndependent (ZMod 2) (fun j : J =>
      quadraticPolar (y (E.symm (E (pairs j).1))) (y (E.symm (E (pairs j).2)))) at hprod
    simpa only [Equiv.symm_apply_apply] using hprod
  have hmem (j : J) : quadraticPolar (y (pairs j).1) (y (pairs j).2) ∈ R := by
    rcases j with j | j | j | j
    · exact quadraticPolar_mem_quadratic_range A (ha j.val.1).1 (ha j.val.2).2
    · exact quadraticPolar_mem_quadratic_range A (ha j.1).1 (hc j.2).1
    · have hs : quadraticPolar (a j.2) (b j.1) = quadraticPolar (b j.1) (a j.2) := by
        funext z
        rw [quadraticPolar_apply, quadraticPolar_apply]
        exact add_comm _ _
      change quadraticPolar (a j.2) (b j.1) ∈ R
      rw [hs]
      exact quadraticPolar_mem_quadratic_range A (hb j.1).1 (ha j.2).2
    · exact quadraticPolar_mem_quadratic_range A (hb j.1).1 (hc j.2).1
  let z (j : J) : R := ⟨quadraticPolar (y (pairs j).1) (y (pairs j).2), hmem j⟩
  have hz : LinearIndependent (ZMod 2) z := LinearIndependent.of_comp R.subtype hprod'
  have hrank : Fintype.card J ≤ Module.finrank (ZMod 2) R := hz.fintype_card_le_finrank
  simp only [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hrank
  have hstr := strict_pair_card_add t
  have heven : t * (t + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases h : t % 2 = 0
    · simp [h]
    · have h' : (t + 1) % 2 = 0 := by omega
      simp [h']
  have hsum : t * t = Fintype.card {z : Fin t × Fin t // z.1 < z.2} + t * (t + 1) / 2 := by
    rw [Nat.mul_add, Nat.mul_one] at hstr heven ⊢
    omega
  rw [hf, hi, add_mul, mul_add t, mul_add p, hsum]
  omega

/-- The rank lower bound with only the fixed-space dimension as input. -/
theorem quadratic_rank_lower {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
    let r := d - f
    let m := min f r
    f * r - m * (m + 1) / 2 ≤
      Module.finrank (ZMod 2) ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range := by
  let B := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
  let f := Module.finrank (ZMod 2) B.ker
  let r := d - f
  let m := min f r
  let t := Module.finrank (ZMod 2) (B.ker ⊓ B.range : Submodule (ZMod 2) (Fin d → ZMod 2))
  have hB := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hB
  have hr : Module.finrank (ZMod 2) B.range = r := by
    change Module.finrank (ZMod 2) B.range + f = d at hB
    omega
  have htf : t ≤ f := Submodule.finrank_mono inf_le_left
  have htr : t ≤ r := hr ▸ Submodule.finrank_mono (show B.ker ⊓ B.range ≤ B.range from inf_le_right)
  have htm : t ≤ m := le_min htf htr
  have hterm : t * (t + 1) / 2 ≤ m * (m + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul htm (Nat.add_le_add_right htm 1))
  dsimp only
  apply Nat.sub_le_iff_le_add.mpr
  have h := quadratic_rank_add_intersection_bound A
  change f * Module.finrank (ZMod 2) B.range ≤ _ + t * (t + 1) / 2 at h
  rw [hr] at h
  exact h.trans (Nat.add_le_add_left hterm _)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.quadratic_rank_add_intersection_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadratic_rank_add_intersection_bound

/-- info: 'Erdos1160.Higman.quadratic_rank_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadratic_rank_lower
