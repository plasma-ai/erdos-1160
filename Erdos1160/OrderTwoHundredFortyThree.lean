module

public import Erdos1160.Classes
import Erdos1160.OrderTwoHundredFortyThreeAbelianCount
import Erdos1160.OrderTwoHundredFortyThreeNonabelian
import Mathlib.Data.Fin.VecNotation

/-!
# An upper bound on the number of groups of order 243

Every group has a central quotient of order eighty-one. The abelian quotient
case contributes at most 2244, the nonabelian class-two case at most 7290,
and the class-three case at most 6561.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- There are at most 16095 groups of order 243 up to isomorphism. -/
theorem g_order243_le : g 243 ≤ 16095 := by
  let A (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ IsAbelian Q ∧
    HasCentralExtension CentralKernelThree Q G
  let P (i : Fin 3) : FiniteGrp.{0} → Prop :=
    ![A, Order243HasClassTwoQuotient, Order243HasClassThreeQuotient] i
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 243) : ∃ i, P i G := by
    obtain ⟨Q, hQ, hExt⟩ := exists_central_extension_order243 G hG
    by_cases ha : IsAbelian Q
    · exact ⟨0, Q, hQ, ha, hExt⟩
    by_cases hc : commutator Q ≤ Subgroup.center Q
    · exact ⟨1, Q, hQ, fun h => ha h.is_comm.comm, hc, hExt⟩
    · exact ⟨2, Q, hQ, hc, hExt⟩
  have hle := g_order243_le_sum_of_cover P hcover
  have ha : gWith A 243 ≤ 2244 := gWith_order243_abelian_central_quotient_le
  have h2 := gWith_order243_class_two_quotient_le
  have h3 := gWith_order243_class_three_quotient_le
  rw [Fin.sum_univ_three] at hle
  change g 243 ≤ gWith A 243 + gWith Order243HasClassTwoQuotient 243 +
    gWith Order243HasClassThreeQuotient 243 at hle
  omega

end Erdos1160

/-- info: 'Erdos1160.g_order243_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order243_le
