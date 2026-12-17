module

public import Erdos1160.SmallDegreeExclusions

/-!
# Combining the degree congruences at eleven and seven

At order 23100, the prime eleven leaves only degree three below nine.
The traceless endomorphisms exclude that degree. The remaining degrees
do not satisfy the equations at seven.
-/

@[expose] public section

open Finset Erdos1160.CharacterRows

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem self_eleven : ForcesSelf 23100 11 2100 10 := by decide +kernel
private theorem self_seven : ForcesSelf 23100 7 3300 3 := by decide +kernel

private def possible : Finset ℕ :=
  (degreeTable 23100).filter fun d => d % 11 ≤ 3 ∨ 8 ≤ d % 11

private theorem below_nine : ∀ d ∈ possible, d < 9 → d = 3 := by decide +kernel

private theorem impossible :
    containsDegree (possible.erase 3) 23100 7 3 2 (possible.erase 3) = false := by
  decide +kernel

private theorem eleven_residue {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ}
    {e : α} (rows : CompleteRows d e 11 10) (z : α) :
    d z % 11 ≤ 3 ∨ 8 ≤ d z % 11 := by
  obtain ⟨v, s, h, D, E, hs, _, _, hk, hE, hn, _, hr⟩ := rows
  have hres := hr z
  norm_num only [Nat.cast_ofNat] at hn hres
  have hs' : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  by_cases hz : z ∈ E
  · have hle := single_le_sum (fun i _ => sq_nonneg (v i)) (mem_univ z)
    rw [ite_eq_left hz, (hE z hz).2] at hres
    rw [(hE z hz).2] at hle
    have hb : (h + s) ^ 2 ≤ 11 := by linarith
    have h' := mem_coefficientRange (t := 11) (b := h + s) (by norm_num; exact hb)
    rw [coefficientRange, mem_Icc, show Nat.sqrt 11 = 3 by decide +kernel] at h'
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < E.card by omega)
  have hne : x ≠ z := fun he => hz (he ▸ hx)
  have hle := single_le_sum (fun i _ => sq_nonneg (v i))
    (mem_erase.mpr ⟨hne, mem_univ x⟩ : x ∈ univ.erase z)
  rw [sum_erase_eq_sub (mem_univ z), (hE x hx).2] at hle
  have hb : v z ^ 2 ≤ 11 := by linarith [sq_nonneg (h + s)]
  have h' := mem_coefficientRange (t := 11) (b := v z) (by norm_num; exact hb)
  rw [coefficientRange, mem_Icc, show Nat.sqrt 11 = 3 by decide +kernel] at h'
  rw [ite_eq_right hz, sub_zero] at hres
  omega

theorem simple_23100_eq_zero : gWith (fun G => IsSimpleGroup G) 23100 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h₁ := complete_rows (by decide) (by decide) rfl (by decide) hG hns self_eleven
  have h₂ := complete_rows (by decide) (by decide) rfl (by decide) hG hns self_seven
  have hd (z : Irr G) (hz : z ≠ Irr.one) : z.degreeNat ∈ possible :=
    mem_filter.mpr ⟨degree_mem hG (by decide) hns z hz, eleven_residue h₁ z⟩
  have hA (z : Irr G) (hz : z ≠ Irr.one) : z.degreeNat ∈ possible.erase 3 := by
    refine mem_erase.mpr ⟨fun h => ?_, hd z hz⟩
    obtain ⟨x, y, hh⟩ := degree_split (u := 3) (v := 3) z h fun i hi hl =>
      Or.inl (dvd_of_eq (below_nine _ (hd i hi) hl).symm)
    omega
  exact Bool.false_ne_true (impossible.symm.trans
    (h₂.containsDegree (by decide) rfl (by decide) (degree_sum hG) degree_one hA
      (.inl (Subset.refl _))))

end Erdos1160.SeedFifteen
