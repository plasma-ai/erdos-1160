module

public import Erdos1160.PrimeSylowCountCheck
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderEighty
import Erdos1160.OrderEightyOne
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderSeventyFive
import Erdos1160.OrderSeventyTwo
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PointwiseSix
import Erdos1160.PrimeCubeCount
import Erdos1160.PrimeGroupCode
import Erdos1160.PrimeTimesSmaller
import Mathlib.Data.Fin.VecNotation

/-!
# The upper half of the cumulative comparison at exponent ten

The Sylow congruence forces a normal subgroup of prime order in 374 of
the orders from 513 through 1023. Other small prime and prime-power
counts leave a separate subtotal over the remaining orders.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Orders in the upper half that require a separate group count. -/
def cumulativeTenUpperHalfRemainingOrders : Finset ℕ :=
  {
  520, 525, 528, 540, 546, 552, 560, 576, 588, 600, 605,
  612, 616, 630, 640, 648, 660, 672, 675, 676, 686, 700,
  702, 720, 726, 728, 729, 735, 750, 756, 760, 768, 784,
  792, 800, 810, 840, 858, 864, 870, 882, 896, 900, 918,
  924, 945, 960, 968, 972, 980, 990, 992, 1000, 1008, 1014
  }

private def largerCofactors : Finset ℕ :=
  {68, 70, 72, 75, 77, 80, 81, 119, 121, 125, 130, 169}

private theorem upper_half_cofactor_le {m : ℕ} (hm : 0 < m)
    (h : m ≤ 64 ∨ m ∈ largerCofactors) : g m ≤ 1068 := by
  rcases h with h | h
  · exact (pointwise_le_six (m := 6) hm h (by decide)).trans g_sixty_four_le_1068
  simp only [largerCofactors, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (g_prime_mul_le_of_lt (p := 17) (m := 4) (by decide) (by decide) (by decide)).trans
      (by rw [g_four]; decide)
  · have h70 := g_prime_mul_le_of_unique_sylow_count (p := 7) (m := 10)
      Nat.prime_seven (by decide) (by
        intro d hd he
        have hle := Nat.le_of_dvd (by decide : 0 < 10) hd
        interval_cases d <;> norm_num [Nat.ModEq] at *)
    exact h70.trans (by rw [show g 10 = 2 from g_twice_prime Nat.prime_five (by decide)]; decide)
  · exact g_seventy_two_le_two_hundred_ninety_one.trans (by decide)
  · exact g_seventy_five_le_four_hundred_eighty_one.trans (by decide)
  · exact (g_prime_mul_le_of_lt (p := 11) (m := 7) (by decide) (by decide) (by decide)).trans
      (by rw [g_prime Nat.prime_seven]; decide)
  · exact g_eighty_le_two_hundred_fifty_two.trans (by decide)
  · exact g_eighty_one_le.trans (by decide)
  · exact (g_prime_mul_le_of_lt (p := 17) (m := 7) (by decide) (by decide) (by decide)).trans
      (by rw [g_prime Nat.prime_seven]; decide)
  · rw [show g 121 = 2 from g_prime_sq (by decide : Nat.Prime 11)]
    decide
  · exact g_one_hundred_twenty_five_le.trans (by decide)
  · exact (g_prime_mul_le_of_lt (p := 13) (m := 10) (by decide) (by decide) (by decide)).trans
      (by rw [show g 10 = 2 from g_twice_prime Nat.prime_five (by decide)]; decide)
  · rw [show g 169 = 2 from g_prime_sq (by decide : Nat.Prime 13)]
    decide

/-- Entry n-513 records a prime whose Sylow subgroup is forced to be normal,
or zero if a separate count is used. -/
private def upperHalfPrimeFactors : Array ℕ :=
  #[
  19, 257, 103, 43, 47, 37, 173, 0, 0, 29, 0, 131, 0, 263, 31, 0, 0, 53,
  59, 19, 41, 89, 107, 67, 179, 269, 11, 0, 0, 271, 181, 17, 109, 0, 0, 137,
  61, 11, 29, 0, 79, 277, 37, 139, 0, 31, 43, 0, 17, 281, 0, 47, 113, 283,
  7, 71, 0, 19, 0, 13, 191, 41, 23, 0, 0, 0, 193, 29, 83, 97, 53, 73,
  13, 293, 0, 0, 31, 59, 197, 37, 0, 11, 5, 149, 199, 23, 0, 0, 0, 43,
  67, 151, 0, 101, 0, 19, 29, 61, 47, 0, 0, 307, 41, 0, 0, 103, 0, 31,
  23, 311, 89, 13, 0, 313, 19, 157, 37, 0, 0, 79, 211, 317, 127, 53, 13, 29,
  71, 0, 0, 107, 0, 23, 43, 19, 0, 0, 59, 13, 31, 163, 0, 109, 131, 41,
  73, 47, 0, 0, 0, 331, 17, 83, 19, 37, 29, 167, 223, 67, 61, 0, 0, 337,
  0, 0, 0, 113, 97, 17, 227, 31, 0, 19, 137, 0, 229, 43, 53, 23, 0, 173,
  11, 347, 139, 29, 41, 349, 233, 0, 0, 0, 37, 11, 47, 353, 101, 59, 0, 71,
  79, 89, 31, 17, 13, 179, 239, 359, 0, 0, 103, 0, 241, 181, 29, 0, 0, 0,
  0, 73, 43, 61, 0, 367, 0, 23, 67, 41, 0, 37, 13, 53, 0, 31, 149, 373,
  83, 17, 107, 0, 0, 47, 251, 29, 151, 0, 0, 379, 23, 0, 0, 127, 109, 191,
  17, 383, 59, 0, 0, 11, 257, 193, 0, 43, 31, 97, 37, 389, 41, 13, 71, 23,
  29, 0, 157, 131, 0, 197, 263, 79, 113, 0, 61, 397, 53, 199, 0, 19, 47, 0,
  89, 401, 73, 67, 23, 31, 269, 101, 0, 0, 0, 29, 271, 37, 163, 17, 43, 409,
  13, 41, 0, 137, 0, 103, 11, 59, 0, 23, 0, 83, 277, 13, 17, 139, 167, 19,
  31, 419, 0, 0, 0, 421, 281, 211, 5, 47, 7, 53, 283, 17, 37, 71, 0, 61,
  19, 107, 0, 0, 0, 43, 41, 431, 0, 0, 173, 433, 0, 31, 79, 0, 67, 109,
  97, 23, 7, 73, 0, 439, 293, 11, 0, 0, 0, 13, 59, 443, 0, 37, 127, 89,
  11, 223, 47, 149, 179, 0, 23, 449, 31, 0, 53, 41, 43, 113, 181, 151, 0, 227,
  101, 7, 0, 19, 83, 457, 61, 229, 131, 0, 0, 23, 307, 461, 71, 0, 37, 463,
  103, 29, 0, 31, 19, 233, 311, 467, 17, 13, 0, 67, 313, 47, 0, 157, 41, 59,
  0, 43, 0, 79, 73, 19, 317, 17, 0, 53, 191, 239, 29, 479, 137, 0, 0, 37,
  107, 241, 193, 23, 0, 0, 19, 97, 0, 0, 139, 487, 13, 61, 0, 163, 89, 0,
  109, 491, 0, 41, 197, 29, 47, 19, 43, 0, 0, 0, 331, 71, 199, 83, 0, 499,
  37, 0, 13, 167, 59, 251, 67, 503, 53, 0, 0, 101, 337, 23, 0, 0, 29, 127,
  113, 509, 0, 17, 0, 73, 31
  ]

private def upperHalfPrime (n : ℕ) : ℕ :=
  upperHalfPrimeFactors[n - 513]?.getD 0

private def knownSmallOrders : Finset ℕ := {529, 578, 625, 722, 841, 867, 961}

private def smallOrderCap (n : ℕ) : ℕ :=
  if n = 625 then 9765625 else if n = 867 then 167042
    else if n = 578 ∨ n = 722 then 5 else 2

private theorem known_small_order_le (n : ℕ) (hn : n ∈ knownSmallOrders) :
    g n ≤ smallOrderCap n := by
  simp only [knownSmallOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show g 529 = 2 from g_prime_sq (by decide : Nat.Prime 23)]
    decide
  · exact g_twice_prime_sq_le_five (by decide : Nat.Prime 17) (by decide)
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact PrimePresentation.g_prime_pow_le (p := 5) (n := 4)
  · exact g_twice_prime_sq_le_five (by decide : Nat.Prime 19) (by decide)
  · rw [show g 841 = 2 from g_prime_sq (by decide : Nat.Prime 29)]
    decide
  · exact g_prime_sq_mul_three_le (by decide : Nat.Prime 17) (by decide)
  · rw [show g 961 = 2 from g_prime_sq (by decide : Nat.Prime 31)]
    decide

private def upperHalfTenKnownCap (n : ℕ) : ℕ :=
  if n.Prime then 1 else if n ∈ knownSmallOrders then smallOrderCap n
    else 1068 * (n / upperHalfPrime n)

private def UpperHalfPrimeCertificate (n : ℕ) : Prop :=
  let p := upperHalfPrime n
  let m := n / p
  n = p * m ∧ p.Prime ∧ 0 < m ∧ p.Coprime m ∧ (m ≤ 64 ∨ m ∈ largerCofactors) ∧
    sylowPrimeCountCheck p m = true

private instance decidableUpperHalfPrimeCertificate (n : ℕ) : Decidable (UpperHalfPrimeCertificate n) := by
  unfold UpperHalfPrimeCertificate
  infer_instance

private def upperHalfOrderCheck (n : ℕ) : Bool :=
  decide (n ∈ cumulativeTenUpperHalfRemainingOrders ∨ n.Prime ∨ n ∈ knownSmallOrders ∨
    UpperHalfPrimeCertificate n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem upper_half_certified_block (b : Fin 16) :
    (List.range' (513 + 32 * b.val) (min 32 (511 - 32 * b.val))).all upperHalfOrderCheck = true := by
  fin_cases b <;> decide +kernel

private theorem upper_half_certified (i : Fin 511) :
    let n := i.val + 513
    n ∈ cumulativeTenUpperHalfRemainingOrders ∨ n.Prime ∨ n ∈ knownSmallOrders ∨
      UpperHalfPrimeCertificate n := by
  let b : Fin 16 := ⟨i.val / 32, by omega⟩
  have hmem : i.val + 513 ∈ List.range' (513 + 32 * b.val) (min 32 (511 - 32 * b.val)) := by
    rw [List.mem_range'_1]
    have hr := Nat.mod_lt i.val (by decide : 0 < 32)
    have he := Nat.mod_add_div i.val 32
    have hi := i.isLt
    dsimp only [b]
    omega
  exact of_decide_eq_true ((List.all_eq_true.mp (upper_half_certified_block b)) _ hmem)

private theorem upper_half_known_count {n : ℕ} (hlo : 513 ≤ n) (hhi : n < 1024)
    (hn : n ∉ cumulativeTenUpperHalfRemainingOrders) : g n ≤ upperHalfTenKnownCap n := by
  let i : Fin 511 := ⟨n - 513, by omega⟩
  have hindex : i.val + 513 = n := Nat.sub_add_cancel hlo
  have hc := upper_half_certified i
  dsimp only at hc
  rw [hindex] at hc
  by_cases hp : n.Prime
  · rw [upperHalfTenKnownCap, ite_eq_left hp, g_prime hp]
  by_cases hs : n ∈ knownSmallOrders
  · rw [upperHalfTenKnownCap, ite_eq_right hp, ite_eq_left hs]
    exact known_small_order_le n hs
  have hcert := ((hc.resolve_left hn).resolve_left hp).resolve_left hs
  let p := upperHalfPrime n
  let m := n / p
  obtain ⟨horder, hp', hm, hcop, hcofactor, hdiv⟩ := hcert
  have hb : g n ≤ m * g m := by
    rw [show n = p * m from horder]
    exact g_prime_mul_le_of_unique_sylow_count hp' hcop
      (fun _ hd he => unique_sylow_count_of_check hp' hm hdiv hd he)
  rw [upperHalfTenKnownCap, ite_eq_right hp, ite_eq_right hs]
  exact hb.trans (by
    change m * g m ≤ 1068 * m
    rw [mul_comm 1068 m]
    exact Nat.mul_le_mul_left _ (upper_half_cofactor_le hm hcofactor))

private def upperHalfChargedCap (n : ℕ) : ℕ :=
  if n ∈ cumulativeTenUpperHalfRemainingOrders then 0 else upperHalfTenKnownCap n

private theorem upper_half_charged_cap_sum_list (k : ℕ) :
    (∑ n ∈ Ico 513 (513 + k), upperHalfChargedCap n) =
      ((List.range k).map fun i => upperHalfChargedCap (513 + i)).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, sum_Ico_succ_top (by omega), ih, List.range_succ, List.map_append, List.sum_append]
    simp

private theorem sum_known_cap_eq_sum_charged_cap (orders : Finset ℕ) :
    (∑ n ∈ orders.filter (· ∉ cumulativeTenUpperHalfRemainingOrders), upperHalfTenKnownCap n) =
      ∑ n ∈ orders, upperHalfChargedCap n := by
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n ∈ cumulativeTenUpperHalfRemainingOrders <;> simp [upperHalfChargedCap, hn]

private def upperHalfCapBlock (b : Fin 16) : List ℕ :=
  List.range' (32 * b.val) (min 32 (511 - 32 * b.val))

private def upperHalfBlockCap : Fin 16 → ℕ :=
  ![304385, 432545, 449639, 10125545, 397302, 412253, 324681, 398369,
    459244, 568182, 709159, 783282, 539343, 557501, 463519, 449633]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem upper_half_block_cap (b : Fin 16) :
    ((upperHalfCapBlock b).map (fun i => upperHalfChargedCap (513 + i))).sum =
      upperHalfBlockCap b := by
  fin_cases b <;> decide +kernel

private theorem sum_map_flatMap {ι κ : Type*} (blocks : List ι) (indices : ι → List κ) (cap : κ → ℕ) :
    ((blocks.flatMap indices).map cap).sum =
      (blocks.map fun b => ((indices b).map cap).sum).sum := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

set_option maxRecDepth 10000 in
private theorem upper_half_charged_cap_sum_blocks :
    ((List.range 511).map (fun i => upperHalfChargedCap (513 + i))).sum = 17374582 := by
  let blocks := List.finRange 16
  let cap := fun i => upperHalfChargedCap (513 + i)
  have hindices : blocks.flatMap upperHalfCapBlock = List.range 511 := by decide +kernel
  have hcaps :
      (blocks.map fun b => ((upperHalfCapBlock b).map cap).sum) = blocks.map upperHalfBlockCap :=
    List.map_congr_left fun b _ => upper_half_block_cap b
  calc
    _ = ((blocks.flatMap upperHalfCapBlock).map cap).sum :=
      congrArg (fun indices => (indices.map cap).sum) hindices.symm
    _ = (blocks.map fun b => ((upperHalfCapBlock b).map cap).sum).sum :=
      sum_map_flatMap blocks upperHalfCapBlock cap
    _ = (blocks.map upperHalfBlockCap).sum := congrArg List.sum hcaps
    _ = _ := by decide +kernel

private theorem upper_half_known_cap_sum :
    (∑ n ∈ (Ico 513 1024).filter (· ∉ cumulativeTenUpperHalfRemainingOrders),
      upperHalfTenKnownCap n) = 17374582 := by
  have hinterval : Ico 513 1024 = Ico 513 (513 + 511) :=
    congrArg (Ico (513 : ℕ)) (by decide : 1024 = 513 + 511)
  calc
    _ = ∑ n ∈ Ico 513 1024, upperHalfChargedCap n := sum_known_cap_eq_sum_charged_cap _
    _ = ∑ n ∈ Ico 513 (513 + 511), upperHalfChargedCap n :=
      congrArg (fun orders : Finset ℕ => ∑ n ∈ orders, upperHalfChargedCap n) hinterval
    _ = ((List.range 511).map (fun i => upperHalfChargedCap (513 + i))).sum :=
      upper_half_charged_cap_sum_list 511
    _ = _ := upper_half_charged_cap_sum_blocks

private theorem sum_le_known_add_remaining (orders : Finset ℕ)
    (hsubset : cumulativeTenUpperHalfRemainingOrders ⊆ orders)
    (hknown : ∀ n ∈ orders, n ∉ cumulativeTenUpperHalfRemainingOrders → g n ≤ upperHalfTenKnownCap n) :
    (∑ n ∈ orders, g n) ≤
      (∑ n ∈ orders.filter (· ∉ cumulativeTenUpperHalfRemainingOrders), upperHalfTenKnownCap n) +
        ∑ n ∈ cumulativeTenUpperHalfRemainingOrders, g n := by
  have hfilter :
      orders.filter (· ∈ cumulativeTenUpperHalfRemainingOrders) =
        cumulativeTenUpperHalfRemainingOrders := by
    ext n
    exact ⟨fun hn => (mem_filter.mp hn).2, fun hn => mem_filter.mpr ⟨hsubset hn, hn⟩⟩
  have hsplit := (sum_filter_not_add_sum_filter orders
    (· ∈ cumulativeTenUpperHalfRemainingOrders) g).symm
  have hcharge :
      (∑ n ∈ orders.filter (· ∉ cumulativeTenUpperHalfRemainingOrders), g n) ≤
        ∑ n ∈ orders.filter (· ∉ cumulativeTenUpperHalfRemainingOrders), upperHalfTenKnownCap n :=
    sum_le_sum fun n hn => hknown n (mem_filter.mp hn).1 (mem_filter.mp hn).2
  rw [hsplit, hfilter]
  exact Nat.add_le_add_right hcharge _

/-- The cumulative upper-half contribution exceeds its residual subtotal
by at most 17374582. -/
theorem cumulative_ten_upper_half_le :
    (∑ n ∈ Ico 513 1024, g n) ≤
      17374582 + ∑ n ∈ cumulativeTenUpperHalfRemainingOrders, g n := by
  have hbounds : ∀ n ∈ cumulativeTenUpperHalfRemainingOrders, 513 ≤ n ∧ n < 1024 := by decide +kernel
  have hsubset : cumulativeTenUpperHalfRemainingOrders ⊆ Ico 513 1024 :=
    fun n hn => mem_Ico.mpr (hbounds n hn)
  have hknown (n : ℕ) (hn : n ∈ Ico 513 1024) (hnot : n ∉ cumulativeTenUpperHalfRemainingOrders) :
      g n ≤ upperHalfTenKnownCap n :=
    upper_half_known_count (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 hnot
  exact (sum_le_known_add_remaining (Ico 513 1024) hsubset hknown).trans_eq
    (congrArg (· + ∑ n ∈ cumulativeTenUpperHalfRemainingOrders, g n) upper_half_known_cap_sum)

end Erdos1160

/--
info: 'Erdos1160.cumulative_ten_upper_half_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_ten_upper_half_le
