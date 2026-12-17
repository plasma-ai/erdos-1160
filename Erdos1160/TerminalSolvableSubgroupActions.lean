module

public import Erdos1160.HighTerminalPermutationCoverage
import OddOrder.FeitThompson

/-! # Solvable subgroup actions of the actual radical quotient -/

@[expose] public section

namespace Erdos1160

local instance terminalSolvableActionPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A solvable subgroup of the radical quotient has a faithful action on its cosets. -/
theorem terminalPermutationDegree_of_solvable_subgroup (G : FiniteGrp.{0})
    (H : Subgroup (G ⧸ solvableRadical G)) [Group.IsSolvable H] :
    HasTerminalPermutationDegree H.index (FiniteGrp.of (G ⧸ solvableRadical G)) := by
  let D := G ⧸ solvableRadical G
  let : Group.IsSolvable H.normalCore := Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective H.normalCore_le)
  have hcore : H.normalCore = ⊥ := quotient_solvableRadical_no_solvable_normal_subgroup G _ H.normalCore_normal inferInstance
  let e := (Finite.equivFin (D ⧸ H)).trans (finCongr H.index_eq_card.symm)
  let f := MulAction.toPermHom D (D ⧸ H)
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
  exact ⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩

/-- The normalizer of a Sylow two-subgroup has a normal two-subgroup and an odd quotient. -/
theorem isSolvable_sylow_two_normalizer {D : Type*} [Group D] [Finite D] (T : Sylow 2 D) :
    Group.IsSolvable (Subgroup.normalizer (T : Set D)) := by
  let N := Subgroup.normalizer (T : Set D)
  let P : Sylow 2 N := T.subtype Subgroup.le_normalizer
  let K := P.toSubgroup
  let : K.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer (show T.toSubgroup ≤ N from Subgroup.le_normalizer)).mpr le_rfl
  let : Group.IsNilpotent K := P.isPGroup'.isNilpotent
  have hodd : Odd (Nat.card (N ⧸ K)) := by
    change Odd K.index
    exact Nat.not_even_iff_odd.mp (fun he => P.not_dvd_index (even_iff_two_dvd.mp he))
  let : Group.IsSolvable (N ⧸ K) := OddOrder.feitThompson hodd
  exact Group.isSolvable_of_subgroup_quotient K

/-- The radical-free terminal acts faithfully with degree its number of Sylow two-subgroups. -/
theorem terminalPermutationDegree_sylow_two_count (G : FiniteGrp.{0}) :
    let D := G ⧸ solvableRadical G
    HasTerminalPermutationDegree (Nat.card (Sylow 2 D)) (FiniteGrp.of D) := by
  let D := G ⧸ solvableRadical G
  let T : Sylow 2 D := default
  let : Group.IsSolvable (Subgroup.normalizer (T : Set D)) := isSolvable_sylow_two_normalizer T
  change HasTerminalPermutationDegree (Nat.card (Sylow 2 D)) (FiniteGrp.of D)
  rw [T.card_eq_index_normalizer]
  exact terminalPermutationDegree_of_solvable_subgroup G (Subgroup.normalizer (T : Set D))

/-- Every small-index solvable subgroup, including a Sylow-two normalizer, suffices for the count. -/
theorem hasAffordableTerminalPermutation_of_solvable_index {m n : ℕ} {G : FiniteGrp.{0}}
    (H : Subgroup (G ⧸ solvableRadical G)) [Group.IsSolvable H]
    (h : H.index ≤ (m - (n.factorization 2 + 1)) / 3) :
    HasAffordableTerminalPermutation m n G :=
  hasAffordableTerminalPermutation_of_third_degree
    (hasTerminalPermutationDegree_mono h (terminalPermutationDegree_of_solvable_subgroup G H))

end Erdos1160
