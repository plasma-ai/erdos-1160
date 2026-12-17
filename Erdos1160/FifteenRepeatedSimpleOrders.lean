module

public import Erdos1160.FifteenRepeatedSimpleRows0
public import Erdos1160.FifteenRepeatedSimpleRows1
public import Erdos1160.FifteenRepeatedSimpleRows2
public import Erdos1160.FifteenRepeatedSimpleRows3
public import Erdos1160.FifteenRepeatedSimpleRows4
public import Erdos1160.FifteenRepeatedSimpleRows5
public import Erdos1160.FifteenRepeatedSimpleRows6

@[expose] public section

open Finset
namespace Erdos1160.SeedFifteen

def repeatedSimpleOrders : Finset ℕ := [16640, 17248, 17680, 17784, 17820, 18876, 19040, 19320, 19712, 20416, 20800, 20944, 21060, 21252, 22200, 22360, 23408, 23436, 23712, 23800, 24960, 25272, 25520, 25536, 25760, 25872, 26000, 26520, 26676, 27456, 28980, 29184, 29640, 31248, 31416, 32200, 32604].toFinset

theorem simple_zero_of_mem_repeatedSimpleOrders {n : ℕ} (hn : n ∈ repeatedSimpleOrders) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  simp only [repeatedSimpleOrders,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact repeated_simple_zero_16640
  · exact repeated_simple_zero_17248
  · exact repeated_simple_zero_17680
  · exact repeated_simple_zero_17784
  · exact repeated_simple_zero_17820
  · exact repeated_simple_zero_18876
  · exact repeated_simple_zero_19040
  · exact repeated_simple_zero_19320
  · exact repeated_simple_zero_19712
  · exact repeated_simple_zero_20416
  · exact repeated_simple_zero_20800
  · exact repeated_simple_zero_20944
  · exact repeated_simple_zero_21060
  · exact repeated_simple_zero_21252
  · exact repeated_simple_zero_22200
  · exact repeated_simple_zero_22360
  · exact repeated_simple_zero_23408
  · exact repeated_simple_zero_23436
  · exact repeated_simple_zero_23712
  · exact repeated_simple_zero_23800
  · exact repeated_simple_zero_24960
  · exact repeated_simple_zero_25272
  · exact repeated_simple_zero_25520
  · exact repeated_simple_zero_25536
  · exact repeated_simple_zero_25760
  · exact repeated_simple_zero_25872
  · exact repeated_simple_zero_26000
  · exact repeated_simple_zero_26520
  · exact repeated_simple_zero_26676
  · exact repeated_simple_zero_27456
  · exact repeated_simple_zero_28980
  · exact repeated_simple_zero_29184
  · exact repeated_simple_zero_29640
  · exact repeated_simple_zero_31248
  · exact repeated_simple_zero_31416
  · exact repeated_simple_zero_32200
  · exact repeated_simple_zero_32604

end Erdos1160.SeedFifteen
