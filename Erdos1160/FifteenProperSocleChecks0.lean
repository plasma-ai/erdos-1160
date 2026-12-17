module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 0 through 3 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_0 : ∀ n ∈ properSocleBlock 0, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([16416, 16464, 16500, 16524, 16560, 16576, 16632, 16640] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_1 : ∀ n ∈ properSocleBlock 1, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([16800, 16848, 16896, 16960, 17100, 17136, 17160, 17172] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_2 : ∀ n ∈ properSocleBlock 2, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([17220, 17248, 17280, 17340, 17360, 17400, 17408, 17424] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_3 : ∀ n ∈ properSocleBlock 3, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([17472, 17556, 17600, 17640, 17680, 17784, 17820, 17856] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
