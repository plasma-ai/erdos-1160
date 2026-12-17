module

public import Erdos1160.HigmanBinaryQuadraticSpectralBound
public import Erdos1160.HigmanInvariantKernelEigenspaceBound
import Erdos1160.HigmanQuadraticPolar
import Erdos1160.HigmanQuadraticRank
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Erdos1160.Higman

private theorem finrank_range_baseChange {K L V W : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (f : V →ₗ[K] W) :
    Module.finrank L (f.baseChange L).range = Module.finrank K f.range := by
  let i := f.range.subtype
  let p := f.rangeRestrict
  obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective f.range.ker_subtype
  have hji := congrArg (LinearMap.baseChange L) hj
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hji
  have hinj : Function.Injective (i.baseChange L) :=
    (show Function.LeftInverse (j.baseChange L) (i.baseChange L) from
      fun x => LinearMap.congr_fun hji x).injective
  have hp : Function.Surjective (p.baseChange L) :=
    LinearMap.baseChange_surjective L f.surjective_rangeRestrict
  have hf : i.comp p = f := rfl
  rw [← hf, LinearMap.baseChange_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp),
    LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange, hf]

private theorem finrank_quadraticEigenspace_one_baseChange (L : Type*) [Field L]
    [Algebra (ZMod 2) L] {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    Module.finrank L (Module.End.eigenspace ((quadraticCoordinateEquiv A).toLinearMap.baseChange L) 1) =
      Module.finrank (ZMod 2) ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).ker := by
  let P := (quadraticCoordinateEquiv A).toLinearMap
  let Q := P - LinearMap.id
  have hbase : Q.baseChange L = P.baseChange L - LinearMap.id := by
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_id]
  have he : Module.End.eigenspace (P.baseChange L) 1 = (Q.baseChange L).ker := by
    ext x
    rw [hbase, LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, one_smul, sub_eq_zero]
  have hL := LinearMap.finrank_range_add_finrank_ker (Q.baseChange L)
  have hK := LinearMap.finrank_range_add_finrank_ker Q
  rw [finrank_range_baseChange, Module.finrank_baseChange] at hL
  rw [he]
  change Module.finrank L (Q.baseChange L).ker = Module.finrank (ZMod 2) Q.ker
  omega

private theorem displacement_disjoint_of_cube_one {d : ℕ} (A : AddAut (Fin d → ZMod 2))
    (hA : Multiplicative.ofAdd A ^ 3 = 1) :
    let T := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
    Disjoint T.ker T.range := by
  let T := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
  apply Submodule.disjoint_def.mpr
  intro w hw hwr
  obtain ⟨v, rfl⟩ := hwr
  have hfix : A (A v - v) = A v - v := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
  have hfix' : A (A v) - A v = A v - v := by simpa only [map_sub] using hfix
  have hc : A (A (A v)) = v := by
    have h := congrArg (fun B : Multiplicative (AddAut (Fin d → ZMod 2)) => B.toAdd v) hA
    exact h
  have hthird : v - A (A v) = A v - v := by
    have h := congrArg A hfix'
    have h₂ : v - A (A v) = A (A v) - A v := by simpa only [map_sub, hc] using h
    exact h₂.trans hfix'
  change A v - v = 0
  have hsum : (A v - v) + (A (A v) - A v) + (v - A (A v)) = 0 := by abel
  rw [hfix', hthird, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, zero_add] at hsum
  exact hsum

private theorem quadratic_displacement_finrank_lower {d : ℕ} (A : AddAut (Fin d → ZMod 2))
    (hA : Multiplicative.ofAdd A ^ 3 = 1) :
    let T := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
    (Module.finrank (ZMod 2) T.ker + 1) * Module.finrank (ZMod 2) T.range ≤
      Module.finrank (ZMod 2) ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range := by
  classical
  let T := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
  let R := ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range
  let f := Module.finrank (ZMod 2) T.ker
  let t := Module.finrank (ZMod 2) T.range
  let a (i : Fin f) : Fin d → ZMod 2 := Module.finBasis (ZMod 2) T.ker i
  let b (j : Fin t) : Fin d → ZMod 2 := Module.finBasis (ZMod 2) T.range j
  have ha (i : Fin f) : a i ∈ T.ker := (Module.finBasis (ZMod 2) T.ker i).property
  have hb (j : Fin t) : b j ∈ T.range := (Module.finBasis (ZMod 2) T.range j).property
  let y : Fin f ⊕ Fin t → Fin d → ZMod 2 := Sum.elim a b
  have hy : LinearIndependent (ZMod 2) y := by
    apply linearIndependent_sum.mpr
    exact ⟨(Module.finBasis (ZMod 2) T.ker).linearIndependent.map' T.ker.subtype T.ker.ker_subtype,
      (Module.finBasis (ZMod 2) T.range).linearIndependent.map' T.range.subtype T.range.ker_subtype,
      (displacement_disjoint_of_cube_one A hA).mono
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr ha))
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb))⟩
  let e : Fin f ⊕ Fin t ≃ Fin (f + t) := finSumFinEquiv
  let x := y ∘ e.symm
  let pair (p : Fin f × Fin t) : {r : Fin (f + t) × Fin (f + t) // r.1 < r.2} :=
    ⟨(e (.inl p.1), e (.inr p.2)), by
      change p.1.val < f + p.2.val
      exact p.1.isLt.trans_le (Nat.le_add_right _ _)⟩
  have hp : Function.Injective pair := fun p q h =>
    Prod.ext (Sum.inl.inj (e.injective (congrArg (fun r => r.val.1) h)))
      (Sum.inr.inj (e.injective (congrArg (fun r => r.val.2) h)))
  have hpol : LinearIndependent (ZMod 2) (fun p : Fin f × Fin t => quadraticPolar (a p.1) (b p.2)) := by
    have h := (quadraticPolar_linearIndependent (hy.comp e.symm e.symm.injective)).comp pair hp
    change LinearIndependent (ZMod 2) (fun p : Fin f × Fin t =>
      quadraticPolar (y (e.symm (e (.inl p.1)))) (y (e.symm (e (.inr p.2))))) at h
    simpa only [Equiv.symm_apply_apply, y, Sum.elim_inl, Sum.elim_inr] using h
  let l : R →ₗ[ZMod 2] Fin d → ZMod 2 := (quadraticDiagonal d).comp R.subtype
  have hl : l.range = T.range := by
    let U := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
    have hD : (quadraticDiagonal d).comp U = T.comp (quadraticDiagonal d) := by
      dsimp only [U, T]
      rw [LinearMap.comp_sub, LinearMap.sub_comp, quadraticDiagonal_comp_equiv,
        LinearMap.comp_id, LinearMap.id_comp]
    have hsur : Function.Surjective (quadraticDiagonal d) :=
      fun v => ⟨quadraticCoordinates v, quadraticDiagonal_coordinates v⟩
    rw [show l = (quadraticDiagonal d).comp R.subtype from rfl, LinearMap.range_comp, R.range_subtype]
    rw [← LinearMap.range_comp, hD,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsur)]
  let z (p : Fin f × Fin t) : l.ker :=
    ⟨⟨quadraticPolar (a p.1) (b p.2), quadraticPolar_mem_quadratic_range A (ha p.1) (hb p.2)⟩,
      LinearMap.mem_ker.mpr (by
        change quadraticDiagonal d (quadraticPolar (a p.1) (b p.2)) = 0
        simp only [quadraticPolar, map_sub, quadraticDiagonal_coordinates]
        abel)⟩
  have hz : LinearIndependent (ZMod 2) z :=
    LinearIndependent.of_comp (R.subtype.comp l.ker.subtype) hpol
  have hcard := hz.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hdim := LinearMap.finrank_range_add_finrank_ker l
  rw [hl] at hdim
  change t + Module.finrank (ZMod 2) l.ker = Module.finrank (ZMod 2) R at hdim
  change (f + 1) * t ≤ Module.finrank (ZMod 2) R
  rw [Nat.add_mul, one_mul]
  omega

/-- For a nontrivial binary rotation with cube one, the universal quadratic
action loses at least `2 * d - 2` dimensions in each eigenspace when `7 ≤ d`. -/
theorem finrank_ternary_quadraticEigenspace_le {d x : ℕ} (hd : 7 ≤ d) (hx : 1 ≤ x)
    (A : AddAut (Fin d → ZMod 2)) (hA : Multiplicative.ofAdd A ^ 3 = 1)
    (hfixed : Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker +
      2 * x = d) (μ : AlgebraicClosure (ZMod 2)) :
    Module.finrank (AlgebraicClosure (ZMod 2))
      (Module.End.eigenspace ((quadraticCoordinateEquiv A).toLinearMap.baseChange
        (AlgebraicClosure (ZMod 2))) μ) ≤ d * (d + 1) / 2 - (2 * d - 2) := by
  let K := AlgebraicClosure (ZMod 2)
  let T := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
  let f := Module.finrank (ZMod 2) T.ker
  let Q := (quadraticCoordinateEquiv A).toLinearMap
  let D := d * (d + 1) / 2
  let E (q : K) := Module.End.eigenspace (Q.baseChange K) q
  change f + 2 * x = d at hfixed
  change Module.finrank K (E μ) ≤ D - (2 * d - 2)
  by_cases hx1 : x = 1
  · have hf : f + 2 = d := by omega
    have hK : Module.finrank K (E 1) = Module.finrank (ZMod 2) (Q - LinearMap.id).ker :=
      finrank_quadraticEigenspace_one_baseChange K A
    by_cases hμ : μ = 1
    · subst μ
      have ht := LinearMap.finrank_range_add_finrank_ker T
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at ht
      change Module.finrank (ZMod 2) T.range + f = d at ht
      have hr := quadratic_displacement_finrank_lower A hA
      change (f + 1) * Module.finrank (ZMod 2) T.range ≤
        Module.finrank (ZMod 2) (Q - LinearMap.id).range at hr
      rw [show Module.finrank (ZMod 2) T.range = 2 by omega, Nat.mul_comm] at hr
      have hsum := LinearMap.finrank_range_add_finrank_ker (Q - LinearMap.id)
      rw [Module.finrank_fintype_fun_eq_card, card_idx] at hsum
      change Module.finrank (ZMod 2) (Q - LinearMap.id).range +
        Module.finrank (ZMod 2) (Q - LinearMap.id).ker = D at hsum
      omega
    · have hdisj : Disjoint (E μ) (E 1) := by
        apply Submodule.disjoint_def.mpr
        intro v hv hw
        have hv' := Module.End.mem_eigenspace_iff.mp hv
        have hw' := Module.End.mem_eigenspace_iff.mp hw
        have hs : (μ - (1 : K)) • v = 0 := by
          calc
            _ = μ • v - (1 : K) • v := sub_smul _ _ _
            _ = 0 := by rw [← hv', ← hw', sub_self]
        exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hμ)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (E μ) (E 1)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
      have hsup := Submodule.finrank_le (E μ ⊔ E 1)
      rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, card_idx] at hsup
      have hlow := quadratic_fixed_finrank_lower A
      change f * (f + 1) / 2 ≤ Module.finrank (ZMod 2) (Q - LinearMap.id).ker at hlow
      have htriangle : d * (d + 1) = f * (f + 1) + 4 * f + 6 := by rw [← hf]; ring
      have hbig : d * 8 ≤ d * (d + 1) := Nat.mul_le_mul_left d (by omega)
      dsimp only [D]
      omega
  · have hx2 : 2 ≤ x := by omega
    have hs : max f ((d - f) / 2) ≤ d - 4 := by omega
    have hspec := two_mul_finrank_quadraticEigenspace_le A μ
    change 2 * Module.finrank K (E μ) ≤ d * (max f ((d - f) / 2) + 1) at hspec
    have hu := Nat.mul_le_mul_left d (show max f ((d - f) / 2) + 1 ≤ d - 3 by omega)
    have hprod : d * (d + 1) = d * (d - 3) + 4 * d := by
      rw [show d + 1 = (d - 3) + 4 by omega, Nat.mul_add, Nat.mul_comm d 4]
    dsimp only [D]
    omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_ternary_quadraticEigenspace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_ternary_quadraticEigenspace_le
