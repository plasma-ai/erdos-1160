module

public import Erdos1160.RadicalSocleBinaryMass
public import Erdos1160.HighSocleExcessCoefficient
import Erdos1160.SolvableRadicalQuotient

/-! # A relative binary bound for the actual terminal group -/

@[expose] public section

namespace Erdos1160

local instance relativeTerminalPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The odd factor in the terminal cancels from the contribution of the solvable radical. -/
theorem binary_core_cube_mul_terminal_odd_fifth_le (G : FiniteGrp.{0}) (T : Sylow 2 G) :
    let d := Nat.card (G ⧸ solvableRadical G)
    (ordProj[2] (Nat.card (G ⧸ T.normalCore))) ^ 3 * oddPart d ^ 5 ≤
      (ordProj[2] d) ^ 3 * oddPart (Nat.card G) ^ 5 := by
  let Q := G ⧸ T.normalCore
  let R := solvableRadical Q
  let D := G ⧸ solvableRadical G
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  have e : (Q ⧸ R) ≃* D := quotientSolvableRadicalEquiv T.normalCore
  obtain ⟨H, _, hodd, hQ⟩ := exists_odd_radical_subgroup_binary_cube_bound T
  have hHr : Nat.card H ≤ oddPart (Nat.card R) := by
    apply Nat.le_of_dvd (odd_oddPart Nat.card_pos.ne').pos
    apply ((Nat.coprime_two_right.mpr hodd).pow_right ((Nat.card R).factorization 2)).dvd_of_dvd_mul_left
    rw [two_pow_mul_oddPart]
    exact H.card_subgroup_dvd_card
  have hcard : Nat.card Q = Nat.card D * Nat.card R := by
    rw [← Nat.card_congr e.toEquiv]
    exact R.card_eq_card_quotient_mul_card_subgroup
  have hoddQ : oddPart (Nat.card Q) = oddPart (Nat.card G) := by
    obtain ⟨u, _, hu, _⟩ := exists_card_sylow_core_quotient T (two_pow_mul_oddPart _).symm
      (odd_oddPart Nat.card_pos.ne').not_two_dvd_nat
    change oddPart (Nat.card (G ⧸ T.normalCore)) = _
    rw [hu]
    exact Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two (odd_oddPart Nat.card_pos.ne').not_two_dvd_nat
  have hoddG : oddPart (Nat.card D) * oddPart (Nat.card R) = oddPart (Nat.card G) := by
    rw [← hoddQ, hcard]
    exact (Nat.ordCompl_mul _ _ 2).symm
  calc
    _ ≤ ((ordProj[2] (Nat.card D)) ^ 3 * Nat.card H ^ 5) * oddPart (Nat.card D) ^ 5 :=
      Nat.mul_le_mul_right _ hQ
    _ ≤ ((ordProj[2] (Nat.card D)) ^ 3 * oddPart (Nat.card R) ^ 5) * oddPart (Nat.card D) ^ 5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHr 5))
    _ = (ordProj[2] (Nat.card D)) ^ 3 * (oddPart (Nat.card D) * oddPart (Nat.card R)) ^ 5 := by
      rw [mul_pow]
      exact mul_right_comm _ _ _ |>.trans (mul_assoc _ _ _)
    _ = _ := by rw [hoddG]

/-- The terminal lies within the core cutoff after accounting for its own odd part. -/
def TerminalBinaryMassFits (n U d : ℕ) : Prop :=
  (ordProj[2] d) ^ 3 * oddPart n ^ 5 < 2 ^ (3 * (U + 1)) * oddPart d ^ 5

theorem hasSmallTwoPartCoreQuotient_of_terminalBinaryMassFits {G : FiniteGrp.{0}} {n U : ℕ}
    (hG : Nat.card G = n) (h : TerminalBinaryMassFits n U (Nat.card (G ⧸ solvableRadical G))) :
    HasSmallTwoPartCoreQuotient U G := by
  let T : Sylow 2 G := default
  have hQ := binary_core_cube_mul_terminal_odd_fifth_le G T
  dsimp only at hQ
  rw [hG] at hQ
  have hx := Nat.lt_of_mul_lt_mul_right (hQ.trans_lt h)
  have he : 2 ^ (3 * (Nat.card (G ⧸ T.normalCore)).factorization 2) < 2 ^ (3 * (U + 1)) := by
    rwa [Nat.mul_comm 3 ((Nat.card (G ⧸ T.normalCore)).factorization 2), pow_mul]
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he
  exact ⟨T, by omega⟩

/-- A row-independent sufficient test uses the fifth power of the terminal odd part. -/
theorem terminalBinaryMassFits_of_relative_third {m n d : ℕ}
    (hs : (oddPart n).log2 ≤ m - (n.factorization 2 + 1))
    (h : (ordProj[2] d) ^ 3 ≤ 2 ^ (m - (n.factorization 2 + 1)) * oddPart d ^ 5) (hd : 0 < d) :
    TerminalBinaryMassFits n (highSocleCoreCutoff (n.factorization 2) m) d := by
  let t := m - (n.factorization 2 + 1)
  let U := highSocleCoreCutoff (n.factorization 2) m
  have ht : 2 * t + 1 ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have hodd : oddPart n < 2 ^ (t + 1) := Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hs 1))
  have hp : 2 ^ t * oddPart n ^ 5 < 2 ^ (3 * (U + 1)) := by
    calc
      _ < 2 ^ t * (2 ^ (t + 1)) ^ 5 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hodd (by decide)) (by positivity)
      _ = 2 ^ (t + (t + 1) * 5) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2 ^ t * oddPart d ^ 5) * oddPart n ^ 5 := Nat.mul_le_mul_right _ h
    _ = (2 ^ t * oddPart n ^ 5) * oddPart d ^ 5 := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right hp (pow_pos (odd_oddPart hd.ne').pos _)

end Erdos1160
