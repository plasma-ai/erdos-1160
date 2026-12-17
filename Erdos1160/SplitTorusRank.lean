module

public import Erdos1160.CyclicProductRank
public import Erdos1160.PrimeSquareBinaryValuation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The diagonal torus in a Sylow two-subgroup of the prime-field plane
-/

@[expose] public section

namespace Erdos1160

local instance splitTorusRankPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def diagonalUnitsHom (F : Type*) [Field F] :
    (Fin 2 → Fˣ) →* Matrix.GeneralLinearGroup (Fin 2) F where
  toFun u :=
    ⟨Matrix.diagonal (fun i => (u i : F)), Matrix.diagonal (fun i => ((u i)⁻¹ : F)),
      by simp [Matrix.diagonal_mul_diagonal],
      by simp [Matrix.diagonal_mul_diagonal]⟩
  map_one' := Units.ext (by simp)
  map_mul' u v := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

private theorem diagonalUnitsHom_injective (F : Type*) [Field F] :
    Function.Injective (diagonalUnitsHom F) := by
  intro u v h
  funext i
  apply Units.ext
  simpa [diagonalUnitsHom] using congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) F => g i i) h

private def splitTorusHom {F : Type*} [Field F] (U : Subgroup Fˣ) :
    U × U →* Matrix.GeneralLinearGroup (Fin 2) F :=
  (diagonalUnitsHom F).comp
    { toFun := fun u i => if i = 0 then u.1.val else u.2.val
      map_one' := by ext i; split <;> rfl
      map_mul' := by
        intro u v
        funext i
        by_cases hi : i = 0 <;> simp [hi] }

private theorem splitTorusHom_injective {F : Type*} [Field F] (U : Subgroup Fˣ) :
    Function.Injective (splitTorusHom U) := by
  intro u v h
  have hdiag := diagonalUnitsHom_injective F h
  apply Prod.ext <;> apply Subtype.ext
  · simpa [splitTorusHom] using congrFun hdiag 0
  · simpa [splitTorusHom] using congrFun hdiag 1

/-- A Sylow two-subgroup of the prime-field plane contains a diagonal subgroup
isomorphic to two copies of the Sylow two-subgroup of the multiplicative group. -/
theorem exists_sylow_two_with_split_torus {p : ℕ} [Fact p.Prime] :
    ∃ (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
      (D : Subgroup S) (U : Sylow 2 (ZMod p)ˣ),
        Nonempty (D ≃* U × U) ∧ Nat.card D = (2 ^ (p - 1).factorization 2) ^ 2 := by
  let U : Sylow 2 (ZMod p)ˣ := Classical.choice inferInstance
  have hU : Nat.card U = 2 ^ (p - 1).factorization 2 := by
    rw [U.card_eq_multiplicity, Nat.card_eq_fintype_card, ZMod.card_units]
  let f := splitTorusHom U.toSubgroup
  have hf : Function.Injective f := splitTorusHom_injective U.toSubgroup
  let T := f.range
  have hprod : IsPGroup 2 (U × U) := by
    apply IsPGroup.of_card (n := (p - 1).factorization 2 + (p - 1).factorization 2)
    rw [Nat.card_prod, hU, pow_add]
  have hT : IsPGroup 2 T := hprod.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨S, hTS⟩ := hT.exists_le_sylow
  let D := T.subgroupOf S.toSubgroup
  let e : D ≃* U × U :=
    (Subgroup.subgroupOfEquivOfLe hTS).trans (MonoidHom.ofInjective hf).symm
  refine ⟨S, D, U, ⟨e⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, hU, pow_two]

/-- For a prime congruent to one modulo four, the diagonal torus has index
two in a Sylow two-subgroup of the general linear group of the plane. -/
theorem exists_index_two_split_torus_of_one_mod_four {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    ∃ (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
      (D : Subgroup S) (U : Sylow 2 (ZMod p)ˣ), D.index = 2 ∧ Nonempty (D ≃* U × U) := by
  obtain ⟨S, D, U, he, hD⟩ := exists_sylow_two_with_split_torus (p := p)
  have h := D.card_mul_index
  rw [hD, card_sylow_two_gl_two_of_mod_four_eq_one hp4 S] at h
  have hpos : 0 < (2 ^ (p - 1).factorization 2) ^ 2 := by positivity
  exact ⟨S, D, U, Nat.eq_of_mul_eq_mul_left hpos (h.trans (mul_comm _ _)), he⟩

/-- Over a prime field of order congruent to one modulo four,
every binary subgroup of the general linear group of the plane has rank at most three. -/
theorem rank_two_pgroup_gl_two_le_three_of_one_mod_four {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (T : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
    (hT : IsPGroup 2 T) : Group.rank T ≤ 3 := by
  obtain ⟨S, D, U, hD, ⟨e⟩⟩ := exists_index_two_split_torus_of_one_mod_four hp4
  obtain ⟨V, hTV⟩ := hT.exists_le_sylow
  let g : T →* S := (V.equiv S).toMonoidHom.comp (Subgroup.inclusion hTV)
  have hg : Function.Injective g := (V.equiv S).injective.comp (Subgroup.inclusion_injective hTV)
  let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  let : IsCyclic U := isCyclic_of_injective U.toSubgroup.subtype U.toSubgroup.subtype_injective
  rw [Group.rank_congr (MonoidHom.ofInjective hg)]
  exact group_rank_subgroup_le_three_of_index_dvd_two_injective_prod
    D (by simp [hD]) e.toMonoidHom e.injective g.range

end Erdos1160

/-- info: 'Erdos1160.exists_sylow_two_with_split_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_two_with_split_torus

/-- info: 'Erdos1160.exists_index_two_split_torus_of_one_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_index_two_split_torus_of_one_mod_four

/-- info: 'Erdos1160.rank_two_pgroup_gl_two_le_three_of_one_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_pgroup_gl_two_le_three_of_one_mod_four
