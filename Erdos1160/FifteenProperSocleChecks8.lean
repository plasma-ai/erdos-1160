module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 32 through 35 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_32 : ∀ n ∈ properSocleBlock 32, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([31020, 31200, 31212, 31248, 31320, 31360, 31416, 31500] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_33 : ∀ n ∈ properSocleBlock 33, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([31584, 31680, 31740, 31744, 31752, 31824, 31920, 32016] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_34 : ∀ n ∈ properSocleBlock 34, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([32032, 32040, 32076, 32120, 32136, 32200, 32256, 32340] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_35 : ∀ n ∈ properSocleBlock 35, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([32400, 32604, 32640, 32736, 32760] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
