module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 28 through 31 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_28 : ∀ n ∈ properSocleBlock 28, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([29040, 29120, 29160, 29184, 29376, 29400, 29484, 29568] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_29 : ∀ n ∈ properSocleBlock 29, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([29580, 29640, 29700, 29760, 29808, 29952, 29988, 30000] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_30 : ∀ n ∈ properSocleBlock 30, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([30192, 30240, 30360, 30400, 30420, 30576, 30600, 30624] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_31 : ∀ n ∈ properSocleBlock 31, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([30672, 30720, 30780, 30800, 30888, 30912, 30996, 31000] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
