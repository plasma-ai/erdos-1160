module

public import Erdos1160.FifteenProperSocleCheck
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-! # Proper simple socle bounds for blocks 8 through 11 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem proper_socle_block_8 : ∀ n ∈ properSocleBlock 8, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([19656, 19712, 19760, 19800, 19840, 19968, 20160, 20196] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_9 : ∀ n ∈ properSocleBlock 9, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([20280, 20328, 20400, 20412, 20416, 20448, 20480, 20520] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_10 : ∀ n ∈ properSocleBlock 10, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([20580, 20592, 20664, 20748, 20800, 20808, 20832, 20880] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem proper_socle_block_11 : ∀ n ∈ properSocleBlock 11, ProperSocleCheck n := by
  intro n hn
  change n ∈ ([20944, 21000, 21060, 21120, 21168, 21240, 21252, 21384] : List ℕ) at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Erdos1160.SeedFifteen
