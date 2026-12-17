module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 4 through 7 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_4 : ∀ n ∈ properSocleBlock 4, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([17920, 17952, 18000, 18032, 18048, 18144, 18216, 18240] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_5 : ∀ n ∈ properSocleBlock 5, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([18252, 18360, 18432, 18468, 18480, 18560, 18564, 18576] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_6 : ∀ n ∈ properSocleBlock 6, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([18720, 18816, 18876, 18900, 18960, 19008, 19040, 19136] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_7 : ∀ n ∈ properSocleBlock 7, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([19140, 19200, 19320, 19344, 19404, 19440, 19584, 19600] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
