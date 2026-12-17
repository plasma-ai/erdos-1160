module

public import Erdos1160.ProperSimpleRows0
public import Erdos1160.ProperSimpleRows1
public import Erdos1160.ProperSimpleRows2
public import Erdos1160.ProperSimpleRows3
public import Erdos1160.ProperSimpleRows4
public import Erdos1160.ProperSimpleRows5

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properSimpleAmbientOrders : Finset ℕ := [4320, 4536, 4680, 4928, 5040, 5148, 5460, 5616, 5760, 5940, 6048, 6240, 6300, 6336, 6480, 6600, 6720, 6804, 6864, 7488, 7560, 7800, 7920, 8064, 8100, 8160].toFinset

private def properSimpleCharge : ℕ → ℕ
  | 4320 => 102686136655368470329
  | 4536 => 5041612274116820881394200
  | 4680 => 3870744
  | 4928 => 72257920
  | 5040 => 6682211288335102923618845
  | 5148 => 4721640
  | 5460 => 33808
  | 5616 => 28338365712
  | 5760 => 4999275155467474651786939
  | 5940 => 4581030208
  | 6048 => 60034336719261865766280
  | 6240 => 99771639109004
  | 6300 => 1750449445
  | 6336 => 0
  | 6480 => 7903313514606610705277289
  | 6600 => 479001944
  | 6720 => 1796018600923170169900
  | 6804 => 5041611974202276954835800
  | 6864 => 1723398600
  | 7488 => 0
  | 7560 => 6682211594943877930042594
  | 7800 => 846744
  | 7920 => 480723680946339
  | 8064 => 37643601868841285697027855
  | 8100 => 1147126976667654064
  | 8160 => 18893279355203648
  | _ => 0

private theorem radical_free_le_simple_add_charge {n : ℕ} (hn : n ∈ properSimpleAmbientOrders) :
    gWith (fun G => solvableRadical G = ⊥) n ≤ gWith (fun G => IsSimpleGroup G) n + properSimpleCharge n := by
  simp only [properSimpleAmbientOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact radical_free_order4320_le_simple_add
  · exact radical_free_order4536_le_simple_add
  · exact radical_free_order4680_le_simple_add
  · exact radical_free_order4928_le_simple_add
  · exact radical_free_order5040_le_simple_add
  · exact radical_free_order5148_le_simple_add
  · exact radical_free_order5460_le_simple_add
  · exact radical_free_order5616_le_simple_add
  · exact radical_free_order5760_le_simple_add
  · exact radical_free_order5940_le_simple_add
  · exact radical_free_order6048_le_simple_add
  · exact radical_free_order6240_le_simple_add
  · exact radical_free_order6300_le_simple_add
  · exact radical_free_order6336_le_simple_add
  · exact radical_free_order6480_le_simple_add
  · exact radical_free_order6600_le_simple_add
  · exact radical_free_order6720_le_simple_add
  · exact radical_free_order6804_le_simple_add
  · exact radical_free_order6864_le_simple_add
  · exact radical_free_order7488_le_simple_add
  · exact radical_free_order7560_le_simple_add
  · exact radical_free_order7800_le_simple_add
  · exact radical_free_order7920_le_simple_add
  · exact radical_free_order8064_le_simple_add
  · exact radical_free_order8100_le_simple_add
  · exact radical_free_order8160_le_simple_add

theorem radical_free_sum_le_simple_add_of_subset (R : Finset ℕ) (hR : R ⊆ properSimpleAmbientOrders) :
    ∑ n ∈ R, gWith (fun G => solvableRadical G = ⊥) n ≤
      (∑ n ∈ R, gWith (fun G => IsSimpleGroup G) n) + 74055771878571078445279851 := by
  have hsum := Finset.sum_le_sum (s := R) (fun n hn => radical_free_le_simple_add_charge (hR hn))
  rw [Finset.sum_add_distrib] at hsum
  have hb : ∑ n ∈ R, properSimpleCharge n ≤ ∑ n ∈ properSimpleAmbientOrders, properSimpleCharge n :=
    Finset.sum_le_sum_of_subset hR
  have htotal : ∑ n ∈ properSimpleAmbientOrders, properSimpleCharge n = 74055771878571078445279851 := by decide +kernel
  exact hsum.trans (Nat.add_le_add_left (hb.trans_eq htotal) _)

end Erdos1160.SeedThirteen
