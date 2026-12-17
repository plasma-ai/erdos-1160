module

public import Erdos1160.CumulativeFifteen
public import Erdos1160.IntervalChiefCheck
public import Erdos1160.PrimeBinaryRanks
public import Erdos1160.SylowLift

import Erdos1160.NormalPrime
import Erdos1160.OddThreeCoreSquareRemainder
import all Erdos1160.PrimeBinaryRanks
import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.SmallOddPartPointwiseJoin
import Erdos1160.SylowCore

/-!
# Counting groups at several orders with the same odd part

One table bounds the exceptional classes at every divisor. For a normal
Sylow subgroup of prime order, count the actions of the complement instead.
-/

@[expose] public section

namespace Erdos1160.SylowLift

open SeedThirteen ChiefFactors

def bound (p n : ℕ) : ℕ → ℕ :=
  countAt ((divisorsOf n).foldl (fun xs t => (t, row p (countAt xs) t) :: xs) [])

/-- All three checks apply to every divisor of the top order. -/
def Check (p n : ℕ) : Prop :=
  (∀ s ∈ socleFactoredDivisors n, s.primeFactors.card ≤ 2 ∨ noCharacter s p) ∧ SmallQuotients p n ∧
    ∀ t ∈ socleFactoredDivisors n, row p (bound p n) t ≤ bound p n t

noncomputable instance (p n : ℕ) : Decidable (Check p n) := by
  unfold Check
  infer_instance

theorem prime_le {p n u : ℕ} (hp : p.Prime) (hn : 0 < n) (h : Check p n)
    (hcop : p.Coprime u) (hd : p * u ∣ n) :
    g (p * u) ≤ u * g u + bound p n (p * u) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hex, hs, hc⟩ := h
  rw [socleFactoredDivisors_eq] at hex
  have hsol (G : FiniteGrp.{0}) (hG : Nat.card G = p * u) : Group.IsSolvable G := by
    refine isSolvable_of_simple_divisor_orders ?_ G hG
    intro H hd' hi
    let : IsSimpleGroup H := hi
    by_contra hns
    have ho := socleOrder_of_simple H hns
    rcases hex _ (Nat.mem_divisors.mpr ⟨hd'.trans hd, hn.ne'⟩) with h | h
    · exact ho.divisor (Or.inr (Or.inl h))
    exact character_test ho h
  have hcover := gWith_le_add_of_order_cover (n := p * u) (P := fun _ => True)
    (Q := HasNormalPrime p) (R := Exceptional p) (by
      intro G hG _
      by_cases h : Subsingleton (Sylow p G)
      · let P : Sylow p G := default
        have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := u)
          (by simpa only [pow_one] using hG) (hp.coprime_iff_not_dvd.mp hcop)
        exact Or.inl ⟨P.toSubgroup, P.normal_of_subsingleton, by simpa using hP.1⟩
      · exact Or.inr ⟨hsol G hG, h⟩)
  simpa only [g, gWith, and_true] using hcover.trans (Nat.add_le_add
    (normal_prime_classes_le p u hcop) (exceptional_le hn hs _ hc _ hd))

def Family (p q : ℕ) : Prop :=
  let n := 2 ^ 12 * (p * q)
  p.Prime ∧ q.Prime ∧ q ≠ 2 ∧ q ≤ 5 ∧ p.Coprime (2 ^ 12 * q) ∧ Check p n ∧
    bound p n (2 ^ 10 * (p * q)) ≤ 2 ^ 190 ∧
    bound p n (2 ^ 11 * (p * q)) ≤ 2 ^ 240 ∧ bound p n n ≤ 2 ^ 290

noncomputable instance (p q : ℕ) : Decidable (Family p q) := by
  unfold Family
  infer_instance

private theorem family_le {p q a : ℕ} (hf : Family p q) (ha : a ≤ 12) :
    g (2 ^ a * (p * q)) ≤ (if a ≤ 10 then 2 ^ 166 else 2 ^ 210) +
      bound p (2 ^ 12 * (p * q)) (2 ^ a * (p * q)) := by
  obtain ⟨hp, hq, ho, hq', hcop, hc, _⟩ := hf
  let : Fact q.Prime := ⟨hq⟩
  have hd := mul_dvd_mul_right (pow_dvd_pow 2 ha) q
  have he (b : ℕ) : 2 ^ b * (p * q) = p * (2 ^ b * q) := mul_left_comm _ _ _
  have h := prime_le (n := 2 ^ 12 * (p * q)) hp
    (Nat.mul_pos (by decide) (Nat.mul_pos hp.pos hq.pos)) hc
    (hcop.of_dvd_right hd) (by rw [he 12]; exact mul_dvd_mul_left _ hd)
  rw [he a]
  refine h.trans (Nat.add_le_add_right ?_ _)
  split
  · rename_i hten
    have hq₀ := Nat.mul_pos (Nat.two_pow_pos a) hq.pos
    have hu : 2 ^ a * q ≤ 2 ^ 13 :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos hten) hq').trans (by decide)
    exact Nat.mul_le_mul hu ((pointwise_le_fifteen hq₀ hu (by decide)).trans
      PrimeBinary.binary_thirteen) |>.trans (by decide)
  have hle := (g_two_pow_mul_mono_left q (show a ≤ 13 by omega)).trans
    (PrimeBinary.thirteen_le ho)
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos ha) hq') hle).trans
    (by decide)

theorem comparison {p q a m : ℕ} (hf : Family p q) (ha : a ≤ 12) (hm : 16 ≤ m)
    (ham : a + 6 ≤ m) : g (2 ^ a * (p * q)) < g (2 ^ m) := by
  have h := hf
  obtain ⟨_, _, _, _, _, _, h₀, h₁, h₂⟩ := h
  by_cases hten : a ≤ 10
  · have hle := (g_two_pow_mul_mono_left (p * q) hten).trans (family_le hf (by decide))
    exact lt_of_le_of_lt (hle.trans (Nat.add_le_add_left h₀ _))
      (lt_of_lt_of_le (by decide +kernel) ((Higman.higmanLowerBoundEval_le 16).trans
        (g_pow_mono hm)))
  by_cases he : a ≤ 11
  · have hle := (g_two_pow_mul_mono_left (p * q) he).trans (family_le hf (by decide))
    exact lt_of_le_of_lt (hle.trans (Nat.add_le_add_left h₁ _))
      (lt_of_lt_of_le (by decide +kernel) ((Higman.higmanLowerBoundEval_le 17).trans
        (g_pow_mono (by omega))))
  · have hle := (g_two_pow_mul_mono_left (p * q) ha).trans (family_le hf (by decide))
    exact lt_of_le_of_lt (hle.trans (Nat.add_le_add_left h₂ _))
      (lt_of_lt_of_le (by decide +kernel) ((Higman.higmanLowerBoundEval_le 18).trans
        (g_pow_mono (by omega))))

end Erdos1160.SylowLift

/-- info: 'Erdos1160.SylowLift.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowLift.comparison
