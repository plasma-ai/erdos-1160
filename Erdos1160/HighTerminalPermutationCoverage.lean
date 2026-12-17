module

public import Erdos1160.TerminalFaithfulPermutationCensus
public import Erdos1160.RelativeTerminalBinaryMass
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SolvableOddCoreQuotient

/-! # The high-row count of terminal groups with faithful permutation actions -/

@[expose] public section

open Finset Equiv

namespace Erdos1160

/-- The terminal's faithful permutation census and its actual binary part fit the row. -/
def HasAffordableTerminalPermutation (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  HasTerminalPermutationDegree (terminalPermutationDegreeBudget (highSocleExcessBits a m)) D ∧
    (ordProj[2] (Nat.card D) ≤ 2 ^ ((m - (a + 1)) / 3) ∨
      TerminalBinaryMassFits n (highSocleCoreCutoff a m) (Nat.card D))

/-- No condition on the solvable radical is needed for this terminal count. -/
theorem mul_sum_high_terminal_permutation_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasAffordableTerminalPermutation m n) n) ≤ g (2 ^ m) := by
  let P (b : ℕ) := HasTerminalPermutationDegree (terminalPermutationDegreeBudget b)
  let U (n : ℕ) := highSocleCoreCutoff (n.factorization 2) m
  have hroot (b d : ℕ) (hd : 0 < d) : gWith (fun E => solvableRadical E = ⊥ ∧ P b E) d ≤
      2 ^ b * chiefFactorEnvelope d := by
    calc
      _ ≤ gWith (P b) d := Higman.gWith_le_of_order_cover fun _ _ h => h.2
      _ ≤ _ := gWith_terminalPermutationDegree_le _ d
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (terminalPermutationDegreeBudget_cost b)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (chiefFactorEnvelope_pos hd)
  refine le_trans (Nat.mul_le_mul_left L (sum_le_sum ?_))
    (mul_sum_high_socle_excess_le_of_core_cutoff P (fun b => hasTerminalPermutationDegree_mulEquiv_iff _)
      hroot hpower hM U (fun _ _ _ => le_rfl) hbudget)
  intro n hn
  obtain ⟨hi, _, _⟩ := mem_filter.mp hn
  obtain ⟨h1, hnm⟩ := mem_Ico.mp hi
  have hstep : n.factorization 2 + (oddPart n).log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le (odd_oddPart (by omega : n ≠ 0)).pos.ne')).trans_eq
      (two_pow_mul_oddPart n)).trans_lt hnm
  apply Higman.gWith_le_of_order_cover
  intro G hG h
  obtain ⟨hf, hbin⟩ := h
  have hst : (oddPart n).log2 ≤ m - (n.factorization 2 + 1) := by omega
  refine ⟨?_, hf⟩
  rcases hbin with hbin | hmass
  · obtain ⟨T, hT⟩ := hasSmallTwoPartCoreQuotient_of_terminal_binary_third hG hst hbin
    exact ⟨T, hT.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  · exact hasSmallTwoPartCoreQuotient_of_terminalBinaryMassFits hG hmass

theorem hasAffordableTerminalPermutation_of_third_degree {m n : ℕ} {G : FiniteGrp.{0}}
    (h : HasSolvableRadicalQuotientIn (HasTerminalPermutationDegree ((m - (n.factorization 2 + 1)) / 3)) G) :
    HasAffordableTerminalPermutation m n G :=
  ⟨hasTerminalPermutationDegree_mono third_le_terminalPermutationDegreeBudget h,
    Or.inl (binary_part_le_two_pow_terminal_degree h)⟩

theorem hasAffordableTerminalPermutation_of_relative_third {m n : ℕ} {G : FiniteGrp.{0}}
    (hs : (oddPart n).log2 ≤ m - (n.factorization 2 + 1))
    (hf : HasTerminalPermutationDegree (terminalPermutationDegreeBudget (highSocleExcessBits (n.factorization 2) m))
      (FiniteGrp.of (G ⧸ solvableRadical G)))
    (h : (ordProj[2] (Nat.card (G ⧸ solvableRadical G))) ^ 3 ≤
      2 ^ (m - (n.factorization 2 + 1)) * oddPart (Nat.card (G ⧸ solvableRadical G)) ^ 5) :
    HasAffordableTerminalPermutation m n G :=
  ⟨hf, Or.inr (terminalBinaryMassFits_of_relative_third hs h Nat.card_pos)⟩

/-- The binary Sylow cosets yield an unconditional faithful action of the radical quotient. -/
theorem terminalPermutationDegree_oddPart (G : FiniteGrp.{0}) :
    let D := FiniteGrp.of (G ⧸ solvableRadical G)
    HasTerminalPermutationDegree (oddPart (Nat.card D)) D := by
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 D := default
  let H := P.toSubgroup
  let : Group.IsNilpotent H.normalCore := (P.isPGroup'.to_le H.normalCore_le).isNilpotent
  have hrad : ∀ L : Subgroup D, L.Normal → Group.IsSolvable L → L = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G
  have hb : H.normalCore = ⊥ := hrad _ H.normalCore_normal inferInstance
  have hidx : H.index = oddPart (Nat.card D) :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (two_pow_mul_oddPart _).symm
      (odd_oddPart Nat.card_pos.ne').not_two_dvd_nat).2
  let e := (Finite.equivFin (D ⧸ H)).trans (finCongr (H.index_eq_card.symm.trans hidx))
  let f := MulAction.toPermHom D (D ⧸ H)
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hb)
  exact ⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩

theorem hasAffordableTerminalPermutation_of_oddPart {m n : ℕ} {G : FiniteGrp.{0}}
    (h : oddPart (Nat.card (G ⧸ solvableRadical G)) ≤ (m - (n.factorization 2 + 1)) / 3) :
    HasAffordableTerminalPermutation m n G :=
  hasAffordableTerminalPermutation_of_third_degree
    (hasTerminalPermutationDegree_mono h (terminalPermutationDegree_oddPart G))

end Erdos1160

/-- info: 'Erdos1160.mul_sum_high_terminal_permutation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_high_terminal_permutation_le
