module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 12 through 15 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_12 : ∀ n ∈ properSocleBlock 12, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([21420, 21504, 21560, 21600, 21660, 21780, 21840, 21888] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_13 : ∀ n ∈ properSocleBlock 13, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([21924, 22000, 22032, 22080, 22176, 22200, 22264, 22308] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_14 : ∀ n ∈ properSocleBlock 14, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([22356, 22360, 22400, 22464, 22500, 22528, 22560, 22680] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_15 : ∀ n ∈ properSocleBlock 15, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([22800, 22896, 22932, 23040, 23100, 23112, 23184, 23256] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
