module

public import Erdos1160.GeneralLinearGroupBlockDiagonal
public import Erdos1160.PrimeCubeBinaryValuation
public import Erdos1160.PrimeFourthIrreducibleObstruction

/-!
# The common eigenvector in dimension three over an odd prime field
-/

@[expose] public section

namespace Erdos1160

open Matrix
open scoped Pointwise

local instance primeFourthBlockEigenvectorPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (p : ℕ) [Fact p.Prime]

local notation "V₃" => (Fin 3 → ZMod p)
local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) (ZMod p)
local notation "GL₃" => Matrix.GeneralLinearGroup (Fin 3) (ZMod p)

/-- The standard linear action of the matrix group in dimension three. -/
def primeFieldLinearThree : GL₃ ≃* (V₃ ≃ₗ[ZMod p] V₃) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

private theorem scalarBlock_zero_in_last_column (A : GL₂) (b : (ZMod p)ˣ)
    {i : Fin 3} (hi : i ≠ Fin.last 2) :
    (scalarBlockGeneralLinearGroup (ZMod p) 2 (A, b) : Matrix (Fin 3) (Fin 3) (ZMod p))
      i (Fin.last 2) = 0 := by
  let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
  let B := (generalLinearGroupFinOneEquiv (ZMod p)).symm b
  change fromBlocks (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
    (B : Matrix (Fin 1) (Fin 1) (ZMod p)) (e.symm i) (e.symm (Fin.last 2)) = 0
  have he : e.symm (Fin.last 2) = Sum.inr 0 := finSumFinEquiv_symm_last
  rw [he]
  cases h : e.symm i with
  | inl j => rfl
  | inr j =>
    have hj : j = 0 := Subsingleton.elim _ _
    have hi' : e.symm i = e.symm (Fin.last 2) := by rw [h, hj, he]
    exact (hi (e.symm.injective hi')).elim

private theorem scalarBlock_last_eigenvector (A : GL₂) (b : (ZMod p)ˣ) :
    ∃ c : ZMod p, primeFieldLinearThree p (scalarBlockGeneralLinearGroup (ZMod p) 2 (A, b))
        (Pi.single (Fin.last 2) 1) = c • (Pi.single (Fin.last 2) 1 : V₃) := by
  let M := (scalarBlockGeneralLinearGroup (ZMod p) 2 (A, b) : Matrix (Fin 3) (Fin 3) (ZMod p))
  refine ⟨M (Fin.last 2) (Fin.last 2), ?_⟩
  change M *ᵥ Pi.single (Fin.last 2) 1 = M (Fin.last 2) (Fin.last 2) • Pi.single (Fin.last 2) 1
  rw [Matrix.mulVec_single_one]
  funext i
  by_cases hi : i = Fin.last 2
  · subst i
    simp [Matrix.col_apply]
  · change M i (Fin.last 2) =
      M (Fin.last 2) (Fin.last 2) * (Pi.single (Fin.last 2) (1 : ZMod p) : V₃) i
    rw [Pi.single_eq_of_ne hi, mul_zero]
    exact scalarBlock_zero_in_last_column p A b hi

/-- Every binary subgroup of the odd prime-field linear group in dimension
three has a common eigenvector over the prime field. -/
theorem exists_joint_eigenvector_of_two_pgroup_gl_three (hp2 : p ≠ 2)
    (T : Subgroup GL₃) (hT : IsPGroup 2 T) :
    ∃ v : V₃, v ≠ 0 ∧ ∃ χ : T → ZMod p,
      ∀ t : T, primeFieldLinearThree p (t : GL₃) v = χ t • v := by
  classical
  let R : Sylow 2 GL₃ := Classical.choice inferInstance
  let S : Sylow 2 GL₂ := Classical.choice inferInstance
  let U : Sylow 2 (ZMod p)ˣ := Classical.choice inferInstance
  let i := S.toSubgroup.subtype.prodMap U.toSubgroup.subtype
  let j := (scalarBlockGeneralLinearGroup (ZMod p) 2).comp i
  have hi : Function.Injective i := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hj : Function.Injective j := (scalarBlockGeneralLinearGroup_injective (ZMod p) 2).comp hi
  have hcard : Nat.card j.range = 2 ^ (Nat.card GL₃).factorization 2 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hj).toEquiv, Nat.card_prod,
      ← card_sylow_two_gl_three_eq_card_gl_two_mul_units hp2 R S U, R.card_eq_multiplicity]
  let B := Sylow.ofCard j.range hcard
  obtain ⟨P, hP⟩ := hT.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq GL₃ B P
  let v₀ : V₃ := Pi.single (Fin.last 2) 1
  let v := primeFieldLinearThree p g v₀
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have he : (1 : ZMod p) = 0 := by simpa [v₀] using congrFun h (Fin.last 2)
    exact one_ne_zero he
  have hv : v ≠ 0 := fun h => hv₀ ((primeFieldLinearThree p g).injective
    (h.trans (map_zero (primeFieldLinearThree p g)).symm))
  have hmove (t : T) : ∃ c : ZMod p, primeFieldLinearThree p (t : GL₃) v = c • v := by
    have ht : (t : GL₃) ∈ (g • B).toSubgroup := hg.symm ▸ hP t.property
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at ht
    obtain ⟨x, hx, hxt⟩ := Subgroup.mem_map.mp ht
    obtain ⟨s, rfl⟩ := MonoidHom.mem_range.mp (show x ∈ j.range from hx)
    obtain ⟨c, hc⟩ := scalarBlock_last_eigenvector p (s.1 : GL₂) (s.2 : (ZMod p)ˣ)
    have htg : (t : GL₃) * g = g * j s := by
      rw [← hxt]
      simp [MulAut.conj_apply, mul_assoc]
    refine ⟨c, ?_⟩
    change primeFieldLinearThree p (t : GL₃) (primeFieldLinearThree p g v₀) =
      c • primeFieldLinearThree p g v₀
    calc
      _ = primeFieldLinearThree p ((t : GL₃) * g) v₀ := by
        simp only [map_mul, LinearEquiv.mul_apply]
      _ = primeFieldLinearThree p (g * j s) v₀ := by rw [htg]
      _ = _ := by
        rw [map_mul, LinearEquiv.mul_apply]
        change primeFieldLinearThree p g (primeFieldLinearThree p
          (scalarBlockGeneralLinearGroup (ZMod p) 2 ((s.1 : GL₂), (s.2 : (ZMod p)ˣ))) v₀) = _
        rw [hc, map_smul]
  choose χ hχ using hmove
  exact ⟨v, hv, χ, hχ⟩

/-- At a prime at least five, the remaining group of order `2^u * p` with
trivial normal p-core cannot act irreducibly in dimension three. -/
theorem false_of_solvable_irreducible_gl_three_of_odd_prime_cofactor
    (hp5 : 5 ≤ p) (H : Subgroup GL₃) [Group.IsSolvable H] {u : ℕ}
    (hH : Nat.card H = 2 ^ u * p)
    (hPcore : ∀ N : Subgroup H, N.Normal → IsPGroup p N → N = ⊥)
    (hirr : ∀ W : Submodule (ZMod p) V₃, W ≠ ⊥ →
      (∀ g : H, W ≤ W.comap (primeFieldLinearThree p (g : GL₃)).toLinearMap) → W = ⊤) :
    False := by
  let P : Sylow 2 H := Classical.choice inferInstance
  let R := P.normalCore
  let T := R.map H.subtype
  have hT : IsPGroup 2 T := (P.isPGroup'.to_le P.normalCore_le).map H.subtype
  have hp2 : p ≠ 2 := by omega
  obtain ⟨v, hv, χ, hχ⟩ := exists_joint_eigenvector_of_two_pgroup_gl_three p hp2 T hT
  let ρ := (primeFieldLinearThree p).toMonoidHom.comp H.subtype
  have hρ : Function.Injective ρ := (primeFieldLinearThree p).injective.comp H.subtype_injective
  have hDim : Module.finrank (ZMod p) V₃ < p := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  let ι := H.subtype.subgroupMap R
  exact false_of_irreducible_of_odd_prime_cofactor_of_joint_eigenvector ρ
    hp2 hH hPcore hρ hDim hirr P v hv (χ ∘ ι) fun r => hχ (ι r)

end Erdos1160

/-- info: 'Erdos1160.exists_joint_eigenvector_of_two_pgroup_gl_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_joint_eigenvector_of_two_pgroup_gl_three

/-- info: 'Erdos1160.false_of_solvable_irreducible_gl_three_of_odd_prime_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_solvable_irreducible_gl_three_of_odd_prime_cofactor
