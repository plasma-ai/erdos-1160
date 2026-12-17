module

public import Erdos1160.HighCoreSocleFactorObstruction
public import Erdos1160.OddAutomorphismBinaryCube
import Erdos1160.SolvableRadicalQuotient

/-! # The binary part arising from the solvable radical and its terminal socle -/

@[expose] public section

open Finset

namespace Erdos1160

local instance radicalSocleBinaryPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Conjugation on one actual normal odd subgroup of the radical controls the binary
part left over from the radical-free terminal. -/
theorem exists_odd_radical_subgroup_binary_cube_bound {G : Type*} [Group G] [Finite G] (T : Sylow 2 G) :
    let Q := G ⧸ T.normalCore
    let R := solvableRadical Q
    ∃ H : Subgroup R, H.Normal ∧ Odd (Nat.card H) ∧
      (ordProj[2] (Nat.card Q)) ^ 3 ≤ (ordProj[2] (Nat.card (G ⧸ solvableRadical G))) ^ 3 * Nat.card H ^ 5 := by
  let Q := G ⧸ T.normalCore
  let R := solvableRadical Q
  let D := Q ⧸ R
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  have e : D ≃* (G ⧸ solvableRadical G) := quotientSolvableRadicalEquiv T.normalCore
  have hcard : Nat.card Q = Nat.card D * Nat.card R := R.card_eq_card_quotient_mul_card_subgroup
  obtain ⟨H, hH, ho, hRA, _⟩ := exists_odd_radical_subgroup_covering_binary T
  let P : Sylow 2 (MulAut H) := default
  have hP := card_sylow_two_mulAut_odd_solvable_cube_le ho P
  rw [P.card_eq_multiplicity] at hP
  have hR : (ordProj[2] (Nat.card R)) ^ 3 ≤ Nat.card H ^ 5 := (Nat.pow_le_pow_left hRA 3).trans hP
  refine ⟨H, hH, ho, ?_⟩
  change (ordProj[2] (Nat.card Q)) ^ 3 ≤ _
  rw [hcard, Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne', mul_pow, Nat.card_congr e.toEquiv]
  exact Nat.mul_le_mul_left _ hR

/-- Each binary contribution is evaluated in the actual radical and terminal profile.
The permutation part is the exact binary part of k factorial. -/
theorem exists_odd_radical_subgroup_socle_outer_bound {G : FiniteGrp.{0}} (T : Sylow 2 G)
    {k : ℕ} (F : Fin k → FiniteGrp.{0}) [∀ i, IsSimpleGroup (F i)] (hN : ∀ i, ¬ IsMulCommutative (F i))
    (hD : HasRadicalFreeSocleType (∀ i, F i) (FiniteGrp.of (G ⧸ solvableRadical G))) :
    let Q := G ⧸ T.normalCore
    ∃ H : Subgroup (solvableRadical Q), H.Normal ∧ Odd (Nat.card H) ∧
      (ordProj[2] (Nat.card Q)) ^ 3 ≤ ((∏ i, ordProj[2] (Nat.card (F i)) *
        ordProj[2] (Nat.card (OuterAutomorphismGroup (F i)))) * ordProj[2] k.factorial) ^ 3 * Nat.card H ^ 5 := by
  obtain ⟨H, hH, ho, hQ⟩ := exists_odd_radical_subgroup_binary_cube_bound T
  have hprod := binaryPart_le_socle_outer_product F hN (FiniteGrp.of (G ⧸ solvableRadical G)) hD
  exact ⟨H, hH, ho, hQ.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hprod 3))⟩

end Erdos1160
