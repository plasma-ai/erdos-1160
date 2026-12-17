module

public import Erdos1160.PrimeCofactor
import Erdos1160.OrderOneHundredFifty
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderOneHundredSixty
import Erdos1160.OrderOneHundredSixtyTwo
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderTwoHundredFortyThree
import Erdos1160.PointwiseSeven
import Erdos1160.PrimeCubeCount
import Mathlib.Data.Nat.Factors

/-!
# The regular contribution to the exponent-eleven upper half

A computable choice of a normal prime-order Sylow subgroup gives a group
count at 919 orders. The remaining orders are recorded as a finite set.
-/

public section

open Finset

namespace Erdos1160

private def sylowPrimeCountCheck (p m : ℕ) : Bool :=
  (List.range (m / p)).all fun i => !(decide (((i + 1) * p + 1) ∣ m))

private theorem unique_sylow_count_of_check {p m d : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hc : sylowPrimeCountCheck p m = true) (hd : d ∣ m) (he : d ≡ 1 [MOD p]) : d = 1 := by
  by_contra hne
  change d % p = 1 % p at he
  have hr : d % p = 1 := he.trans (Nat.mod_eq_of_lt hp.one_lt)
  have hsum := Nat.mod_add_div d p
  rw [hr] at hsum
  have hq : 0 < d / p := Nat.pos_of_ne_zero fun h =>
    hne (by simpa only [h, mul_zero, add_zero] using hsum.symm)
  let i := d / p - 1
  have hi : i < m / p :=
    (Nat.sub_lt hq (by decide)).trans_le (Nat.div_le_div_right (Nat.le_of_dvd hm hd))
  have hdi : (i + 1) * p + 1 = d := by
    rw [show i + 1 = d / p by dsimp [i]; omega]
    simpa only [Nat.add_comm, Nat.mul_comm] using hsum
  have hn := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simp only [hdi, decide_eq_true hd, Bool.not_true, Bool.false_eq_true] at hn

private def SylowPrimeCertificate (n p : ℕ) : Prop :=
  let m := n / p
  n = p * m ∧ p.Prime ∧ 0 < m ∧ p.Coprime m ∧
    sylowPrimeCountCheck p m = true

private instance decidableSylowPrimeCertificate (n p : ℕ) :
    Decidable (SylowPrimeCertificate n p) := by
  unfold SylowPrimeCertificate
  infer_instance

private theorem g_le_of_sylow_prime_certificate {n p : ℕ}
    (h : SylowPrimeCertificate n p) : g n ≤ (n / p) * g (n / p) := by
  obtain ⟨horder, hp, hm, hcop, hdiv⟩ := h
  calc
    g n = g (p * (n / p)) := congrArg g horder
    _ ≤ (n / p) * g (n / p) :=
      g_prime_mul_le_of_unique_sylow_count hp hcop fun _ => unique_sylow_count_of_check hp hm hdiv

private def chooseSylowPrime (n : ℕ) (allowed : ℕ → Bool) : Option ℕ :=
  n.primeFactorsList.reverse.find? fun p => allowed (n / p) && decide (SylowPrimeCertificate n p)

private theorem choose_sylow_prime_spec {n p : ℕ} {allowed : ℕ → Bool}
    (h : chooseSylowPrime n allowed = some p) :
    allowed (n / p) = true ∧ SylowPrimeCertificate n p := by
  have hg := List.find?_some h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hg

private def largerPrimeCofactors : Finset ℕ := {136, 140, 172, 175, 182, 209, 230, 238, 279}

private def largerCofactors : Finset ℕ :=
  largerPrimeCofactors ∪ {147, 150, 160, 162, 169, 243, 289, 343}

private theorem larger_prime_cofactor_covered :
    ∀ m ∈ largerPrimeCofactors, (chooseSylowPrime m fun r => decide (r ≤ 64)).isSome = true := by
  decide +kernel

private theorem larger_prime_cofactor_le {m : ℕ} (h : m ∈ largerPrimeCofactors) : g m ≤ 2 ^ 18 := by
  have hc := larger_prime_cofactor_covered m h
  generalize he : chooseSylowPrime m (fun r => decide (r ≤ 64)) = p at hc
  cases p with
  | none => contradiction
  | some p =>
    obtain ⟨hsmall, hcert⟩ := choose_sylow_prime_spec he
    have hm : 0 < m / p := hcert.2.2.1
    have hle : m / p ≤ 64 := of_decide_eq_true hsmall
    have hsmall_count : g (m / p) ≤ 1068 :=
      (pointwise_le_six (m := 6) hm hle (by decide)).trans g_sixty_four_le_1068
    calc
      g m ≤ (m / p) * g (m / p) := g_le_of_sylow_prime_certificate hcert
      _ ≤ 64 * 1068 := Nat.mul_le_mul hle hsmall_count
      _ ≤ _ := by decide

private theorem cofactor_le {m : ℕ} (hm : 0 < m) (h : m ≤ 128 ∨ m ∈ largerCofactors) :
    g m ≤ 2 ^ 18 := by
  rcases h with h | h
  · exact (pointwise_le_seven (m := 7) hm h (by decide)).trans
      (g_one_hundred_twenty_eight_le.trans (by decide))
  rw [largerCofactors, mem_union] at h
  rcases h with h | h
  · exact larger_prime_cofactor_le h
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_one_hundred_forty_seven_le.trans (by decide)
  · exact g_one_hundred_fifty_le.trans (by decide)
  · exact g_one_hundred_sixty_le.trans (by decide)
  · exact g_one_hundred_sixty_two_le.trans (by decide)
  · rw [show g 169 = 2 from g_prime_sq (by decide : Nat.Prime 13)]; decide
  · exact g_order243_le.trans (by decide)
  · rw [show g 289 = 2 from g_prime_sq (by decide : Nat.Prime 17)]; decide
  · exact (g_prime_cube_le (by decide : Nat.Prime 7)).trans (by decide)

private def upperPrime (n : ℕ) : Option ℕ :=
  chooseSylowPrime n fun m => decide (m ≤ 128 ∨ m ∈ largerCofactors)

/-- Upper-half orders outside the normal prime-order count and the order-1536 estimate. -/
def cumulativeElevenResidualOrders : Finset ℕ :=
  ((Ico 1025 2048).erase 1536).filter fun n => (upperPrime n).isNone

private theorem regular_count {n : ℕ} (hd : (upperPrime n).isNone = false) :
    g n ≤ 2 ^ 18 * 343 := by
  generalize hp : upperPrime n = p at hd
  cases p with
  | none => contradiction
  | some p =>
    obtain ⟨hallowed, hcert⟩ := choose_sylow_prime_spec hp
    have hm : 0 < n / p := hcert.2.2.1
    have ha : n / p ≤ 128 ∨ n / p ∈ largerCofactors := of_decide_eq_true hallowed
    have hc : ∀ m ∈ largerCofactors, m ≤ 343 := by decide +kernel
    have hle : n / p ≤ 343 := ha.elim (fun h => h.trans (by decide)) (hc _)
    calc
      g n ≤ (n / p) * g (n / p) := g_le_of_sylow_prime_certificate hcert
      _ ≤ 343 * 2 ^ 18 := Nat.mul_le_mul hle (cofactor_le hm ha)
      _ = _ := Nat.mul_comm _ _

/-- Bound the sum outside a distinguished subset using a uniform
pointwise count and the size of the starting set. -/
private theorem sum_le_regular_add_residual (s r : Finset ℕ) {C B : ℕ}
    (hsub : r ⊆ s) (hcount : ∀ n ∈ s, n ∉ r → g n ≤ C) (hbudget : s.card * C ≤ B) :
    (∑ n ∈ s, g n) ≤ B + ∑ n ∈ r, g n := by
  have hregular : (∑ n ∈ s \ r, g n) ≤ B := by
    calc
      _ ≤ ∑ _n ∈ s \ r, C :=
        sum_le_sum fun n hn => hcount n (mem_sdiff.mp hn).1 (mem_sdiff.mp hn).2
      _ = (s \ r).card * C := by simp
      _ ≤ s.card * C := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
      _ ≤ B := hbudget
  calc
    _ = (∑ n ∈ s \ r, g n) + ∑ n ∈ r, g n := (sum_sdiff hsub).symm
    _ ≤ _ := Nat.add_le_add_right hregular _

private theorem cumulative_eleven_regular_budget :
    ((Ico 1025 2048).erase 1536).card * (2 ^ 18 * 343) ≤ 91893530624 := by
  let I := (Ico 1025 2048).erase 1536
  have hI : I.card = 1022 := by
    simp [I, card_erase_of_mem (show 1536 ∈ Ico 1025 2048 by simp), Nat.card_Ico]
  change I.card * (2 ^ 18 * 343) ≤ 91893530624
  rw [hI]
  decide

private theorem cumulative_eleven_residual_orders_subset :
    cumulativeElevenResidualOrders ⊆ (Ico 1025 2048).erase 1536 := by
  unfold cumulativeElevenResidualOrders
  exact filter_subset _ _

private theorem cumulative_eleven_regular_count_of_not_mem {n : ℕ}
    (hn : n ∈ (Ico 1025 2048).erase 1536) (hnot : n ∉ cumulativeElevenResidualOrders) :
    g n ≤ 2 ^ 18 * 343 := by
  apply regular_count
  apply Bool.eq_false_of_not_eq_true
  intro hsel
  apply hnot
  unfold cumulativeElevenResidualOrders
  exact mem_filter.mpr ⟨hn, hsel⟩

/-- The remaining subtotal differs from the upper subtotal without order 1536
by at most 91893530624. -/
theorem cumulative_eleven_other_upper_le_regular_add_residual :
    (∑ n ∈ (Ico 1025 2048).erase 1536, g n) ≤
      91893530624 + ∑ n ∈ cumulativeElevenResidualOrders, g n :=
  sum_le_regular_add_residual ((Ico 1025 2048).erase 1536) cumulativeElevenResidualOrders
    (C := 2 ^ 18 * 343) (B := 91893530624) cumulative_eleven_residual_orders_subset
    (fun _ => cumulative_eleven_regular_count_of_not_mem) cumulative_eleven_regular_budget

/-- A bound on the 103 residual orders supplies the remaining exponent-eleven upper budget. -/
theorem cumulative_eleven_other_upper_le_two_pow49_of_residual
    (h : (∑ n ∈ cumulativeElevenResidualOrders, g n) ≤ 562858059890688) :
    (∑ n ∈ (Ico 1025 2048).erase 1536, g n) ≤ 2 ^ 49 := by
  calc
    _ ≤ 91893530624 + ∑ n ∈ cumulativeElevenResidualOrders, g n :=
      cumulative_eleven_other_upper_le_regular_add_residual
    _ ≤ 91893530624 + 562858059890688 := Nat.add_le_add_left h _
    _ = 2 ^ 49 := by decide

/-- info: 'Erdos1160.cumulative_eleven_other_upper_le_two_pow49_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cumulative_eleven_other_upper_le_two_pow49_of_residual

end Erdos1160
