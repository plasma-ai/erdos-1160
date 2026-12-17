module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 16 through 19 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_16 : ∀ n ∈ properSocleBlock 16, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([23400, 23408, 23436, 23520, 23616, 23712, 23760, 23800] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_17 : ∀ n ∈ properSocleBlock 17, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([23808, 23868, 23940, 24000, 24024, 24108, 24192, 24200] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_18 : ∀ n ∈ properSocleBlock 18, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([24288, 24300, 24360, 24480, 24576, 24624, 24640, 24696] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_19 : ∀ n ∈ properSocleBlock 19, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([24800, 24864, 24948, 24960, 25080, 25088, 25200, 25272] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
