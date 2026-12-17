module

public import Erdos1160.RegularTerminalCoreFreeCoverage
public import Erdos1160.SmallPermutationChiefFactorCount

import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.NormalSylowTwoNilpotentComplementTail
import Mathlib.Data.Nat.Find

/-! # A terminal census from finite faithful actions -/

@[expose] public section

open Finset Equiv

namespace Erdos1160

/-- A group with a faithful action on the given number of points. -/
def HasTerminalPermutationDegree (k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ f : G →* Perm (Fin k), Function.Injective f

theorem hasTerminalPermutationDegree_mono {k l : ℕ} {G : FiniteGrp.{0}} (hkl : k ≤ l)
    (h : HasTerminalPermutationDegree k G) : HasTerminalPermutationDegree l G := by
  obtain ⟨f, hf⟩ := h
  let j := Fin.castLEEmb hkl
  exact ⟨(Perm.viaEmbeddingHom j).comp f, (Perm.viaEmbeddingHom_injective j).comp hf⟩

theorem hasTerminalPermutationDegree_mulEquiv_iff (k : ℕ) (G H : FiniteGrp.{0}) (e : G ≃* H) :
    HasTerminalPermutationDegree k G ↔ HasTerminalPermutationDegree k H := by
  exact ⟨fun ⟨f, hf⟩ => ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.injective⟩,
    fun ⟨f, hf⟩ => ⟨f.comp e.toMonoidHom, hf.comp e.injective⟩⟩

/-- Every subgroup image is determined up to isomorphism by a tuple in the symmetric group. -/
theorem gWith_terminalPermutationDegree_le (k d : ℕ) :
    gWith (HasTerminalPermutationDegree k) d ≤ 2 ^ (k * (k.log2 + 1)) ^ 2 := by
  let l := k * (k.log2 + 1)
  have hfac : k.factorial ≤ 2 ^ l := by
    calc
      _ ≤ k ^ k := Nat.factorial_le_pow k
      _ ≤ (2 ^ (k.log2 + 1)) ^ k := Nat.pow_le_pow_left Nat.lt_log2_self.le _
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  refine le_trans ?_ ((gWith_of_embeds_perm_rank_le k d l).trans ?_)
  · apply Higman.gWith_le_of_order_cover
    intro G hG h
    obtain ⟨f, hf⟩ := h
    have hsmall : d ≤ k.factorial := by
      have he := Nat.card_le_card_of_injective f hf
      simpa only [hG, Nat.card_perm, Nat.card_fin] using he
    have hw : d.primeFactorsList.length ≤ l := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      exact (two_pow_primeFactorsList_length_le (hG ▸ Nat.card_pos).ne').trans (hsmall.trans hfac)
    exact ⟨⟨f, hf⟩, (rank_le_prime_factor_length G).trans (hG ▸ hw)⟩
  · calc
      _ ≤ (2 ^ l) ^ l := Nat.pow_le_pow_left hfac _
      _ = _ := by rw [← pow_mul, ← pow_two]

/-- The largest degree whose tuple census fits the ambient terminal allowance. -/
def terminalPermutationDegreeBudget (b : ℕ) : ℕ :=
  Nat.findGreatest (fun k => (k * (k.log2 + 1)) ^ 2 ≤ b) b

theorem terminalPermutationDegreeBudget_cost (b : ℕ) :
    (terminalPermutationDegreeBudget b * ((terminalPermutationDegreeBudget b).log2 + 1)) ^ 2 ≤ b :=
  Nat.findGreatest_spec (P := fun k => (k * (k.log2 + 1)) ^ 2 ≤ b) (m := 0) (Nat.zero_le _) (by simp)

private theorem log_succ_sq_le_pow (l : ℕ) : (l + 1) ^ 2 ≤ 4 * 2 ^ l := by
  cases l with
  | zero => decide
  | succ l =>
    cases l with
    | zero => decide
    | succ l =>
      induction l with
      | zero => decide
      | succ l ih =>
        calc
          (l + 4) ^ 2 ≤ 2 * (l + 3) ^ 2 := by nlinarith only [Nat.zero_le l, Nat.zero_le (l ^ 2)]
          _ ≤ 2 * (4 * 2 ^ (l + 2)) := Nat.mul_le_mul_left _ ih
          _ = 4 * 2 ^ (l + 3) := by rw [pow_succ (2 : ℕ) (l + 2)]; ring

theorem third_le_terminalPermutationDegreeBudget {a m : ℕ} :
    (m - (a + 1)) / 3 ≤ terminalPermutationDegreeBudget (highSocleExcessBits a m) := by
  let t := m - (a + 1)
  let k := t / 3
  have hk : 3 * k ≤ t := Nat.mul_div_le t 3
  have hc : (k * (k.log2 + 1)) ^ 2 ≤ highSocleExcessBits a m := by
    by_cases hz : k = 0
    · simp [hz]
    have hlog := (log_succ_sq_le_pow k.log2).trans (Nat.mul_le_mul_left 4 (Nat.log2_self_le hz))
    change (k * (k.log2 + 1)) ^ 2 ≤ (60 * t ^ 3 + (2 * a - 5 * t) ^ 2 * t) / 180
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 180)).mpr
    have hp := Nat.pow_le_pow_left hk 3
    have hmul := Nat.mul_le_mul_left (k ^ 2) hlog
    rw [mul_pow]
    nlinarith only [hmul, hp, Nat.zero_le (k ^ 3), Nat.zero_le ((2 * a - 5 * t) ^ 2 * t)]
  refine Nat.le_findGreatest (P := fun j => (j * (j.log2 + 1)) ^ 2 ≤ highSocleExcessBits a m) ?_ hc
  calc
    k ≤ k * (k.log2 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (k * (k.log2 + 1)) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    _ ≤ _ := hc

theorem binary_part_le_two_pow_terminal_degree {D : FiniteGrp.{0}} {k : ℕ}
    (h : HasTerminalPermutationDegree k D) : ordProj[2] (Nat.card D) ≤ 2 ^ k := by
  obtain ⟨f, hf⟩ := h
  have hdiv := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_perm, Nat.card_fin] at hdiv
  exact (Nat.le_of_dvd (Nat.two_pow_pos _) (Nat.ordProj_dvd_ordProj_of_dvd (Nat.factorial_ne_zero k) hdiv 2)).trans
    (pow_factorial_factorization_le_two_pow Nat.prime_two k)

end Erdos1160
