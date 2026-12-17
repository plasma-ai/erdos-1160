module

public import Erdos1160.OrbitProfileModels
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.GroupTheory.Sylow
import Erdos1160.SylowCore
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Seven-free point stabilizers in an action of an order-42 group -/

@[expose] public section

open Subgroup MulAction Equiv Finset

namespace Erdos1160

abbrev FortyTwoTag (A : FiniteGrp.{0}) := Sylow 3 A ⊕ Sylow 3 A ⊕ Sylow 2 A ⊕ Unit

def fortyTwoWeight (A : FiniteGrp.{0}) : FortyTwoTag A → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3) (fun _ => 6)))

def fortyTwoStabilizer (A : FiniteGrp.{0}) : FortyTwoTag A → Subgroup A :=
  Sum.elim (fun R => normalizer (R : Set A)) (Sum.elim (fun R => R.toSubgroup)
    (Sum.elim (fun R => R.toSubgroup) (fun _ => ⊥)))

noncomputable def fortyTwoWords (A : FiniteGrp.{0}) : Finset (List (FortyTwoTag A)) := by
  classical
  let : Fintype (Sylow 2 A) := Fintype.ofFinite _
  let : Fintype (Sylow 3 A) := Fintype.ofFinite _
  exact (range 9).biUnion fun n => orbitProfileWords (fortyTwoWeight A) n n

theorem card_fortyTwoWords_le (A : FiniteGrp.{0}) (ha : Nat.card A = 42) :
    (fortyTwoWords A).card ≤ 19161417 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fintype (Sylow 2 A) := Fintype.ofFinite _
  let : Fintype (Sylow 3 A) := Fintype.ofFinite _
  let T : Sylow 2 A := default
  let R : Sylow 3 A := default
  have h2d := T.card_dvd_index
  have h3d := R.card_dvd_index
  rw [(sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 21) ha (by decide)).2] at h2d
  rw [(sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 14) ha (by decide)).2] at h3d
  have h2 : Fintype.card (Sylow 2 A) ≤ 21 := Fintype.card_eq_nat_card ▸ Nat.le_of_dvd (by decide) h2d
  have test : ∀ d ∈ (14 : ℕ).divisors, d ≡ 1 [MOD 3] → d ≤ 7 := by decide
  have h3 : Fintype.card (Sylow 3 A) ≤ 7 := Fintype.card_eq_nat_card ▸
    test _ (Nat.mem_divisors.mpr ⟨h3d,by decide⟩) (card_sylow_modEq_one _ _)
  let B (n : ℕ) := [1,7,56,462,3773,30821,251861,2058014,16816422][n]!
  have hre : ∀ j : Fin 9, 0 < j.val → 7 * B (j.val-1) +
      7 * (if 2 ≤ j.val then B (j.val-2) else 0) +
      21 * (if 3 ≤ j.val then B (j.val-3) else 0) +
      (if 6 ≤ j.val then B (j.val-6) else 0) ≤ B j.val := by decide +kernel
  have each (n : ℕ) (hn : n ∈ range 9) :
      (orbitProfileWords (fortyTwoWeight A) n n).card ≤ B n := by
    apply card_orbitProfileWords_le _ B (by decide) _ _ _ (le_refl n)
    intro j hj hp
    have hb := hre ⟨j,lt_of_le_of_lt hj (mem_range.mp hn)⟩ hp
    change 7 * B (j-1) + 7 * (if 2 ≤ j then B (j-2) else 0) +
      21 * (if 3 ≤ j then B (j-3) else 0) + (if 6 ≤ j then B (j-6) else 0) ≤ B j at hb
    apply le_trans _ hb
    by_cases h2j : 2 ≤ j <;> by_cases h3j : 3 ≤ j <;> by_cases h6j : 6 ≤ j <;>
      simp [fortyTwoWeight,Fintype.sum_sum_type,h2j,h3j,h6j,show 1 ≤ j from hp,Nat.add_assoc] <;> gcongr
  exact (card_biUnion_le.trans (sum_le_sum each)).trans (by decide +kernel : ∑ n ∈ range 9, B n ≤ 19161417)

theorem unique_three_of_seven_free_stabilizer {A : FiniteGrp.{0}} (ha : Nat.card A = 42)
    {K : Subgroup A} (hk : ¬ 7 ∣ Nat.card K) (P Q : Sylow 3 A) (hp : P.toSubgroup ≤ K)
    (hq : Q.toSubgroup ≤ K) : P = Q := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let U := P.subtype hp
  have hP : Nat.card P = 3 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 14) ha (by decide)).1
  have hU : Nat.card U = 3 := (Nat.card_congr (subgroupOfEquivOfLe hp).toEquiv).trans hP
  have hi := U.card_dvd_index
  rw [index_eq_card_div,hU] at hi
  have hdk := K.card_subgroup_dvd_card
  rw [ha] at hdk
  have ht : ∀ k ∈ (42 : ℕ).divisors, ¬ 7 ∣ k → 3 ∣ k → ∀ d ∈ (k/3).divisors, d ≡ 1 [MOD 3] → d = 1 := by decide
  have hd3 : 3 ∣ Nat.card K := hU ▸ U.toSubgroup.card_subgroup_dvd_card
  have hne : Nat.card K / 3 ≠ 0 := by have h := Nat.le_of_dvd Nat.card_pos hd3; omega
  have hh := ht _ (Nat.mem_divisors.mpr ⟨hdk,by decide⟩) hk hd3 _
    (Nat.mem_divisors.mpr ⟨hi,hne⟩) (card_sylow_modEq_one _ _)
  let : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp hh.le
  exact Sylow.subtype_injective (Subsingleton.elim (P.subtype hp) (Q.subtype hq))

end Erdos1160
