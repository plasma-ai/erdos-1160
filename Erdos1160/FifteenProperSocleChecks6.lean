module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 24 through 27 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_24 : ∀ n ∈ properSocleBlock 24, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([27104, 27144, 27200, 27216, 27300, 27360, 27456, 27540] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_25 : ∀ n ∈ properSocleBlock 25, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([27552, 27600, 27648, 27720, 27840, 27864, 27888, 28000] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_26 : ∀ n ∈ properSocleBlock 26, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([28080, 28160, 28224, 28320, 28380, 28392, 28500, 28512] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_27 : ∀ n ∈ properSocleBlock 27, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([28560, 28620, 28672, 28704, 28800, 28860, 28980, 29016] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
