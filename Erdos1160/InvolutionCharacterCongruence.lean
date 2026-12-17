module

public import Erdos1160.External.Burnside.Burnside
import all Erdos1160.External.Burnside.Burnside
import all Erdos1160.InvolutionConjugacy
public import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Determinant

@[expose] public section

open Module

namespace Erdos1160

private theorem involution_trace_split {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : V ≃ₗ[ℂ] V) (hA : Function.Involutive A)
    (hdet : A.toLinearMap.det = 1) :
    ∃ a b : ℕ, finrank ℂ V = a + 2 * b ∧
      LinearMap.trace ℂ V A.toLinearMap = (a : ℂ) - 2 * b := by
  let E := End.eigenspace A.toLinearMap 1
  let F := End.eigenspace A.toLinearMap (-1)
  let h := isCompl_eigenspaces_of_involutive (by norm_num : (2 : ℂ) ≠ 0) hA
  let e := Submodule.prodEquivOfIsCompl E F h
  let f := LinearMap.prodMap (1 : End ℂ E) ((-1 : ℂ) • (1 : End ℂ F))
  have he : A.toLinearMap = e.conj f := by
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    change A (e v) = e (f (e.symm (e v)))
    rw [e.symm_apply_apply]
    simpa [e, f] using apply_prodEquivOfIsCompl_eigenspaces h v
  have hd := LinearMap.det_conj f e
  change (e.conj f).det = f.det at hd
  rw [← he, hdet] at hd
  have hsign : (-1 : ℂ) ^ finrank ℂ F = 1 := by
    simpa [f, LinearMap.det_prodMap, LinearMap.det_smul] using hd.symm
  obtain ⟨b, hb⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hsign
  have hn := e.finrank_eq
  rw [finrank_prod] at hn
  refine ⟨finrank ℂ E, b, by omega, ?_⟩
  rw [he, LinearMap.trace_conj', LinearMap.trace_prodMap']
  simp [LinearMap.trace_one, hb]
  ring

/-- The trace of an involution in a simple nonsolvable group is its degree modulo four. -/
theorem involution_character_value {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (χ : Irr G) (t : G) (ht : t ^ 2 = 1) :
    ∃ z : ℤ, χ t = (z : ℂ) ∧ (χ.degreeNat : ℤ) ≡ z [ZMOD 4] ∧
      -(χ.degreeNat : ℤ) ≤ z ∧ z ≤ χ.degreeNat := by
  classical
  let N := χ.exists_simple'.choose
  let ρ := Representation.ofModule' (k := ℂ) (G := G) N
  let δ : G →* ℂ := LinearMap.det.comp ρ
  have hk : δ.ker = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal δ.ker).resolve_left fun hb => ?_
    apply hns
    apply Group.isSolvable_of_comm
    intro x y
    apply (δ.ker_eq_bot_iff.mp hb)
    rw [map_mul, map_mul, mul_comm]
  have hdet : (ρ t).det = 1 := show t ∈ δ.ker from hk ▸ Subgroup.mem_top _
  have hs : ρ t * ρ t = 1 := by rw [← map_mul, ← sq, ht, map_one]
  have hi : Function.Involutive (ρ t) := fun v =>
    congrArg (fun f : End ℂ N => f v) hs
  let A := LinearEquiv.ofInvolutive (ρ t) hi
  obtain ⟨a, b, hd, htr⟩ := involution_trace_split A hi hdet
  have hχ := χ.exists_simple'.choose_spec.2
  have hdeg : χ.degreeNat = finrank ℂ N := by
    have h := congrArg (fun φ : ClassFunction G => φ 1) hχ
    have he : (χ.degreeNat : ℂ) = finrank ℂ N := by
      simpa [N, MonoidAlgebra.moduleCharacter_one, Irr.degreeNat_spec] using h
    exact_mod_cast he
  have hval : χ t = LinearMap.trace ℂ N (ρ t) := by
    have h := congrArg (fun φ : ClassFunction G => φ t) hχ
    simpa [N, ρ, MonoidAlgebra.moduleCharacter_apply, MonoidAlgebra.ofModule'_eq_actionEnd] using h
  change LinearMap.trace ℂ N (ρ t) = _ at htr
  refine ⟨(a : ℤ) - 2 * b, by simpa using hval.trans htr, ?_⟩
  rw [hdeg, hd]
  push_cast
  refine ⟨Int.modEq_iff_dvd.mpr ⟨-(b : ℤ), by ring⟩, by omega, by omega⟩

/-- Noncentral elements have strictly smaller absolute character value in a faithful
nonprincipal irreducible representation of a simple nonsolvable group. -/
theorem nonprincipal_norm_ne_degree {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) {χ : Irr G} (hn : χ ≠ Irr.one) {g : G} (hg : g ≠ 1) :
    ‖χ g‖ ≠ (χ.degreeNat : ℝ) := by
  intro he
  obtain ⟨lam, _, _, hs⟩ := Irr.exists_scalar_of_norm_eq_degree χ g χ.degreeNat_spec he
  let ρ := Representation.ofModule' (k := ℂ) (G := G) χ.exists_simple'.choose
  have hk : χ.ker = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal χ.ker).resolve_right
    (fun h => hn (Irr.eq_one_of_ker_eq_top χ h))
  have hc : g ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro y
    apply (ρ.ker_eq_bot_iff.mp (show ρ.ker = ⊥ from hk))
    rw [map_mul, map_mul, show ρ g = _ from hs, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have htop := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left
    (fun h => hg (show g ∈ (⊥ : Subgroup G) from h ▸ hc))
  let := Subgroup.center_eq_top_iff.mp htop
  exact hns (Group.isSolvable_of_comm mul_comm)

end Erdos1160

/-- info: 'Erdos1160.involution_character_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.involution_character_value

/-- info: 'Erdos1160.nonprincipal_norm_ne_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonprincipal_norm_ne_degree
