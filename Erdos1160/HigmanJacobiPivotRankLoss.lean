module

public import Erdos1160.HigmanJacobiTriples

/-!
# Rank loss from prescribed evaluations of a scalar Jacobi table

A changed basis can turn the coefficient read at a pivot into a linear
combination of coefficients. Only the entries seen by the scalar pairing
matter for the rank loss at any such evaluation.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem finrank_range_le_restriction_add {A B C : Type*}
    [AddCommGroup A] [Module 𝔽₂ A] [Module.Finite 𝔽₂ A]
    [AddCommGroup B] [Module 𝔽₂ B] [AddCommGroup C] [Module 𝔽₂ C]
    (M : A →ₗ[𝔽₂] B) (R : A →ₗ[𝔽₂] C) :
    Module.finrank 𝔽₂ M.range ≤
      Module.finrank 𝔽₂ (M.domRestrict R.ker).range + Module.finrank 𝔽₂ R.range := by
  let K := (M.domRestrict R.ker).ker
  let i : K →ₗ[𝔽₂] M.ker := (R.ker.subtype.comp K.subtype).codRestrict M.ker
    (fun x => x.property)
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : M.ker => (z : A)) h
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have hM := M.finrank_range_add_finrank_ker
  have hR := R.finrank_range_add_finrank_ker
  have hK := (M.domRestrict R.ker).finrank_range_add_finrank_ker
  change Module.finrank 𝔽₂ K ≤ Module.finrank 𝔽₂ M.ker at hk
  change Module.finrank 𝔽₂ (M.domRestrict R.ker).range + Module.finrank 𝔽₂ K =
    Module.finrank 𝔽₂ R.ker at hK
  omega

/-- Evaluate coefficient tables at any specified list of quadratic-coordinate
vectors. Bivectors from another basis are allowed. -/
def jacobiPivotEvaluation {d k r : ℕ} (p : Fin r → Idx d → 𝔽₂) :
    (Idx d → Fin k → 𝔽₂) →ₗ[𝔽₂] (Fin r → Fin k → 𝔽₂) where
  toFun b i := ∑ q, p i q • b q
  map_add' b c := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' u b := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => smul_comm (p i q) u (b q)

/-- Prescribing one whole coefficient vector at each of `r` evaluations
loses at most `a * r` scalar Jacobi equations for a pairing of rank `a`.
The evaluations are arbitrary, even when the source basis has changed. -/
theorem diagonalJacobi_finrank_range_le_pivot_restriction_add {d k a r : ℕ}
    (hd : a ≤ d) (hk : a ≤ k) (p : Fin r → Idx d → 𝔽₂) :
    d.choose 3 - (d - a).choose 3 ≤
      Module.finrank 𝔽₂ ((jacobiCoefficientMap (diagonalCommutatorPairing hk)).domRestrict
        (jacobiPivotEvaluation (k := k) p).ker).range + a * r := by
  let M := jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)
  let F := jacobiPivotEvaluation (k := k) p
  let R : (Idx d → Fin k → 𝔽₂) →ₗ[𝔽₂] (Fin r → Fin a → 𝔽₂) :=
    { toFun := fun b i j => F b i (Fin.castLE hk j)
      map_add' := fun b c => by funext i j; simp only [map_add, Pi.add_apply]
      map_smul' := fun u b => by funext i j; simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  let extW : (Fin k → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂) :=
    { toFun := fun w j => if j.val < a then 0 else w j
      map_add' := fun w z => by funext j; by_cases h : j.val < a <;> simp [h]
      map_smul' := fun u w => by funext j; by_cases h : j.val < a <;> simp [h] }
  have hF (b : Idx d → Fin k → 𝔽₂) (i : Fin r) :
      F (fun q => extW (b q)) i = extW (F b i) := by
    change (∑ q, p i q • extW (b q)) = extW (∑ q, p i q • b q)
    simp only [map_sum, map_smul]
  have hM (b : Idx d → Fin k → 𝔽₂) : M (fun q => extW (b q)) = 0 := by
    have hf (i : Fin d) (q : Idx d) : diagonalCommutatorPairing hk i (extW (b q)) = 0 := by
      by_cases hi : i.val < a <;> simp [diagonalCommutatorPairing, extW, hi]
    funext t
    simp only [M, jacobiCoefficientMap, LinearMap.coe_mk, AddHom.coe_mk, hf, add_zero, Pi.zero_apply]
  have hRange : (M.domRestrict R.ker).range ≤ (M.domRestrict F.ker).range := by
    rintro _ ⟨b, rfl⟩
    let c : Idx d → Fin k → 𝔽₂ := fun q => extW (b.val q)
    have hce (i : Fin r) : extW (F b.val i) = F b.val i := by
      funext j
      by_cases hj : j.val < a
      · have hz := congrFun (congrFun (LinearMap.mem_ker.mp b.property) i) ⟨j.val, hj⟩
        change F b.val i j = 0 at hz
        simp [extW, hj, hz]
      · simp [extW, hj]
    have hb : b.val - c ∈ F.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub]
      funext i
      change F b.val i - F c i = 0
      rw [show F c i = extW (F b.val i) from hF b.val i, hce i, sub_self]
    refine ⟨⟨b.val - c, hb⟩, ?_⟩
    change M (b.val - c) = M b.val
    rw [map_sub, show M c = 0 from hM b.val, sub_zero]
  have hsmall := Submodule.finrank_mono hRange
  have hrange := finrank_range_le_restriction_add M R
  have hMdim : Module.finrank 𝔽₂ M.range = d.choose 3 - (d - a).choose 3 :=
    (finrank_range_diagonalJacobi hk).trans (card_supportedJacobiTriple hd)
  have hRdim : Module.finrank 𝔽₂ R.range ≤ a * r := by
    refine (Submodule.finrank_le R.range).trans_eq ?_
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card, Nat.mul_comm]
  change d.choose 3 - (d - a).choose 3 ≤ Module.finrank 𝔽₂ (M.domRestrict F.ker).range + a * r
  omega

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.diagonalJacobi_finrank_range_le_pivot_restriction_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.diagonalJacobi_finrank_range_le_pivot_restriction_add
