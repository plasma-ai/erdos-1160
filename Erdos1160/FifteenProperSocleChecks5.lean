module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 20 through 23 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_20 : ∀ n ∈ properSocleBlock 20, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([25280, 25308, 25344, 25480, 25500, 25520, 25536, 25560] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_21 : ∀ n ∈ properSocleBlock 21, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([25600, 25704, 25740, 25760, 25872, 25920, 26000, 26040] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_22 : ∀ n ∈ properSocleBlock 22, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([26100, 26112, 26208, 26244, 26400, 26460, 26496, 26520] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_23 : ∀ n ∈ properSocleBlock 23, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([26676, 26784, 26880, 26928, 27000, 27040, 27060, 27072] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
