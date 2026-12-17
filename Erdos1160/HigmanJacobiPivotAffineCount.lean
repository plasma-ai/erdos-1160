module

public import Erdos1160.HigmanJacobiPivotRankLoss
import Erdos1160.HigmanCoefficientMap
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Affine scalar Jacobi bounds with fixed bivector values

The strict-pair coefficients satisfy the scalar Jacobi equations and
prescribed values at independent bivectors. The diagonal coordinates
contribute to neither condition.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem finrank_binary_rows (I : Type*) [Fintype I] (k : ℕ) :
    Module.finrank 𝔽₂ (I → Fin k → 𝔽₂) = k * Fintype.card I := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card, Nat.mul_comm]

private theorem jacobiPivotEvaluation_surjective {d k r : ℕ}
    (p : Fin r → Idx d → 𝔽₂) (hp : LinearIndependent 𝔽₂ p) :
    Function.Surjective (jacobiPivotEvaluation (k := k) p) := by
  intro z
  let B := Pi.basisFun 𝔽₂ (Fin r)
  let U := B.constr 𝔽₂ p
  have hU : Function.Injective U := B.injective_constr_of_linearIndependent hp
  obtain ⟨T, hT⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU)
  let f : (Idx d → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂) := (B.constr 𝔽₂ z).comp T
  let b (q : Idx d) := f (Pi.single q 1)
  refine ⟨b, ?_⟩
  funext i
  change (∑ q, p i q • b q) = z i
  rw [← Fintype.linearCombination_apply, ← show coefficientLinearMap b =
    Fintype.linearCombination 𝔽₂ b from rfl, coefficientLinearMap_of_single f]
  have hu : U (B i) = p i := B.constr_basis 𝔽₂ p i
  have ht : T (p i) = B i := by
    rw [← hu]
    exact LinearMap.congr_fun hT (B i)
  change B.constr 𝔽₂ z (T (p i)) = z i
  rw [ht, B.constr_basis]

/-- Count the strict-pair tables satisfying scalar Jacobi and prescribed
values at independent bivectors. The bivectors are given by their
coefficients in the same basis as the diagonal scalar pairing. -/
theorem card_diagonalJacobi_zeroDiagonal_pivot_fibre_le {d k a r : ℕ}
    (hd : a ≤ d) (hk : a ≤ k) (p : Fin r → Idx d → 𝔽₂)
    (hp : LinearIndependent 𝔽₂ p)
    (hpdiag : ∀ i j, p i ⟨(j, j), le_rfl⟩ = 0) (B : Fin r → Fin k → 𝔽₂) :
    Nat.card {b : Idx d → Fin k → 𝔽₂ //
      (∀ j, b ⟨(j, j), le_rfl⟩ = 0) ∧
      jacobiCoefficientMap (diagonalCommutatorPairing hk) b = 0 ∧
      jacobiPivotEvaluation p b = B} ≤
      2 ^ (k * (d.choose 2 - r) - (d.choose 3 - (d - a).choose 3 - a * r)) := by
  classical
  let D := Idx d → Fin k → 𝔽₂
  let δ (j : Fin d) : Idx d := ⟨(j, j), le_rfl⟩
  let E : D →ₗ[𝔽₂] (Fin d → Fin k → 𝔽₂) :=
    { toFun := fun b j => b (δ j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Z := E.ker
  let F := jacobiPivotEvaluation (k := k) p
  let M := jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)
  let trim (b : D) (q : Idx d) := if q.val.1 < q.val.2 then b q else 0
  have htrim (b : D) : trim b ∈ Z := by
    apply LinearMap.mem_ker.mpr
    funext j
    change (if j < j then b (δ j) else 0) = 0
    simp
  have hFtrim (b : D) : F (trim b) = F b := by
    funext i
    change (∑ q, p i q • trim b q) = ∑ q, p i q • b q
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q.val.1 < q.val.2
    · simp [trim, hq]
    · have he : q = δ q.val.1 := by
        apply Subtype.ext
        exact Prod.ext rfl (le_antisymm (le_of_not_gt hq) q.property)
      rw [show p i q = 0 from he ▸ hpdiag i q.val.1]
      simp
  have hMtrim (b : D) : M (trim b) = M b := by
    funext t
    simp only [M, jacobiCoefficientMap, LinearMap.coe_mk, AddHom.coe_mk, trim,
      t.property.1, t.property.2, t.property.1.trans t.property.2, ite_true]
  have hE : Function.Surjective E := by
    intro z
    refine ⟨fun q => if q.val.1 = q.val.2 then z q.val.1 else 0, ?_⟩
    funext j
    change (if j = j then z j else 0) = z j
    simp
  have hZdim : Module.finrank 𝔽₂ Z = k * d.choose 2 := by
    have h := E.finrank_range_add_finrank_ker
    have hc : d * (d + 1) / 2 = d + d.choose 2 := by
      calc
        _ = (d + 1).choose 2 := by simp [Nat.choose_two_right, Nat.mul_comm]
        _ = _ := by rw [Nat.choose_succ_succ' d 1, Nat.choose_one_right]
    rw [LinearMap.range_eq_top.mpr hE, finrank_top, finrank_binary_rows, finrank_binary_rows,
      Fintype.card_fin, card_idx, hc, Nat.mul_add] at h
    change k * d + Module.finrank 𝔽₂ Z = k * d + k * d.choose 2 at h
    omega
  let R := F.domRestrict Z
  have hR : Function.Surjective R := by
    intro z
    obtain ⟨b, hb⟩ := jacobiPivotEvaluation_surjective p hp z
    exact ⟨⟨trim b, htrim b⟩, (hFtrim b).trans hb⟩
  have hRdim : Module.finrank 𝔽₂ R.ker = k * (d.choose 2 - r) := by
    have h := R.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hR, finrank_top, finrank_binary_rows, Fintype.card_fin, hZdim] at h
    rw [Nat.mul_sub_left_distrib]
    omega
  let Q := Z ⊓ F.ker
  let e : R.ker ≃ₗ[𝔽₂] Q :=
    { toFun := fun x => ⟨x.val.val, ⟨x.val.property, x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hQdim : Module.finrank 𝔽₂ Q = k * (d.choose 2 - r) := e.finrank_eq.symm.trans hRdim
  let J := M.domRestrict Q
  have hRange : (M.domRestrict F.ker).range ≤ J.range := by
    rintro _ ⟨b, rfl⟩
    have hz : trim b.val ∈ F.ker := LinearMap.mem_ker.mpr
      ((hFtrim b.val).trans (LinearMap.mem_ker.mp b.property))
    exact ⟨⟨trim b.val, ⟨htrim b.val, hz⟩⟩, hMtrim b.val⟩
  have hsave := (diagonalJacobi_finrank_range_le_pivot_restriction_add hd hk p).trans
    (Nat.add_le_add_right (Submodule.finrank_mono hRange) _)
  have hJdim : Module.finrank 𝔽₂ J.ker ≤
      k * (d.choose 2 - r) - (d.choose 3 - (d - a).choose 3 - a * r) := by
    have h := J.finrank_range_add_finrank_ker
    rw [hQdim] at h
    omega
  let S := {b : D // (∀ j, b (δ j) = 0) ∧ M b = 0 ∧ F b = B}
  change Nat.card S ≤ _
  by_cases hS : Nonempty S
  · obtain ⟨b₀⟩ := hS
    let sub (b : S) : Q := ⟨b.val - b₀.val, by
      constructor
      · apply LinearMap.mem_ker.mpr
        funext j
        change b.val (δ j) - b₀.val (δ j) = 0
        rw [b.property.1 j, b₀.property.1 j, sub_zero]
      · apply LinearMap.mem_ker.mpr
        change F (b.val - b₀.val) = 0
        rw [map_sub, b.property.2.2, b₀.property.2.2, sub_self]⟩
    let code (b : S) : J.ker := ⟨sub b, LinearMap.mem_ker.mpr (by
      change M (b.val - b₀.val) = 0
      rw [map_sub, b.property.2.1, b₀.property.2.1, sub_zero])⟩
    have hinj : Function.Injective code := by
      intro x y h
      have he := congrArg (fun z : J.ker => (z.val : D)) h
      change x.val - b₀.val = y.val - b₀.val at he
      exact Subtype.ext (sub_left_inj.mp he)
    calc
      _ ≤ Nat.card J.ker := Nat.card_le_card_of_injective code hinj
      _ = 2 ^ Module.finrank 𝔽₂ J.ker := by
        rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hJdim
  · let : IsEmpty S := not_nonempty_iff.mp hS
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_diagonalJacobi_zeroDiagonal_pivot_fibre_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_diagonalJacobi_zeroDiagonal_pivot_fibre_le
