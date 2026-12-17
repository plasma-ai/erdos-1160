module

public import Erdos1160.CumulativeFifteen
public import Erdos1160.PointwiseFifteenExceptions
public import Erdos1160.Statement
import Erdos1160.Order1024ClassBound
import Erdos1160.Order256RankBudget
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThreeHundredEightyFourRepresentativeBound
import OddOrder.FeitThompson
import all Erdos1160.Order3584Count

/-!
# Normal subgroups of odd order and index at most 1024

An odd normal subgroup lies in the solvable radical. The bound on its
index also bounds the exponent of two by ten. The cubic comparison leaves
only five pairs of exponents, for which the normal subgroup must have
index a power of two. A direct count of the split extensions suffices.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem binary_part_dvd_odd_subgroup_index {n : ℕ} {G : FiniteGrp.{0}} (hG : Nat.card G = n)
    {N : Subgroup G} (ho : Odd (Nat.card N)) : 2 ^ n.factorization 2 ∣ N.index := by
  apply ((Nat.coprime_two_left.mpr ho).pow_left _).dvd_of_dvd_mul_right
  rw [index_mul_card, hG]
  exact Nat.ordProj_dvd n 2

private theorem binary_exp_le_ten {n : ℕ} {G : FiniteGrp.{0}} (hG : Nat.card G = n)
    (h : HasOddNormalSubgroupOfSmallIndex G) : n.factorization 2 ≤ 10 := by
  obtain ⟨N, _, ho, hi⟩ := h
  have hd := binary_part_dvd_odd_subgroup_index hG ho
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero N.index_ne_zero_of_finite) hd).trans hi)

private theorem odd_normal_hall {n : ℕ} (hn : 0 < n) (ha : 9 ≤ n.factorization 2)
    {G : FiniteGrp.{0}} (hG : Nat.card G = n) (h : HasOddNormalSubgroupOfSmallIndex G) :
    HasNormalSolvable (oddPart n) G := by
  obtain ⟨N, hN, ho, hi⟩ := h
  obtain ⟨u, hu⟩ := binary_part_dvd_odd_subgroup_index hG ho
  have he : u * Nat.card N = oddPart n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (n.factorization 2))
    rw [← mul_assoc, ← hu, index_mul_card, hG, two_pow_mul_oddPart]
  have hodd : Odd u := (Nat.odd_mul.mp (he ▸ odd_oddPart hn.ne')).1
  have hbound := Nat.mul_le_mul_right u (Nat.pow_le_pow_right Nat.two_pos ha)
  have hu₁ : u = 1 := by rw [Nat.odd_iff] at hodd; omega
  rw [hu₁, one_mul] at he
  exact ⟨N, hN, OddOrder.feitThompson ho, he⟩

private theorem small_hall_bound {a q k m B C : ℕ} (ho : Odd q) (hq : q ≤ 2 ^ k)
    (hg : g (2 ^ a) ≤ B) (hk : k ≤ 8) (hc : g (2 ^ k) ≤ C)
    (ht : C * (B * (2 ^ k) ^ (2 * a)) ≤ Higman.higmanLowerBoundEval m) :
    gWith (HasNormalSolvable q) (q * 2 ^ a) ≤ g (2 ^ m) := by
  have hq' := (restricted_count_le (fun G => Group.IsSolvable G) q).trans
    ((pointwise_le_eight ho.pos hq hk).trans hc)
  exact (normal_solvable_hall_classes_le a ho).trans
    ((Nat.mul_le_mul hq' (Nat.mul_le_mul hg (Nat.pow_le_pow_left hq _))).trans
      (ht.trans (Higman.higmanLowerBoundEval_le m)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem small_hall_cases {a q m : ℕ} (ho : Odd q) (hnm : 2 ^ a * q ≤ 2 ^ m)
    (ha : a ≤ 10) (hm : 16 ≤ m) (h : 3 * m < 4 * a + 16) :
    gWith (HasNormalSolvable q) (q * 2 ^ a) ≤ g (2 ^ m) := by
  have hcases : (a = 9 ∧ m = 16) ∨ (a = 9 ∧ m = 17) ∨
      (a = 10 ∧ m = 16) ∨ (a = 10 ∧ m = 17) ∨ (a = 10 ∧ m = 18) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact small_hall_bound (k := 7) ho (by omega) order512_le_two_pow48 (by decide)
      g_one_hundred_twenty_eight_le_92480 (by decide +kernel)
  · exact small_hall_bound (k := 8) ho (by omega) order512_le_two_pow48 (by decide)
      order256_count_le_1966301197 (by decide +kernel)
  · exact small_hall_bound (k := 6) ho (by omega) order1024_classes_le_two_pow60 (by decide)
      g_sixty_four_le_267 (by decide +kernel)
  · exact small_hall_bound (k := 7) ho (by omega) order1024_classes_le_two_pow60 (by decide)
      g_one_hundred_twenty_eight_le_92480 (by decide +kernel)
  · exact small_hall_bound (k := 8) ho (by omega) order1024_classes_le_two_pow60 (by decide)
      order256_count_le_1966301197 (by decide +kernel)

/-- At every cutoff the classes admitting an odd normal subgroup of
index at most 1024 satisfy the pointwise comparison. -/
theorem odd_normal_subgroup_pointwise {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) :
    gWith HasOddNormalSubgroupOfSmallIndex n ≤ g (2 ^ m) := by
  by_cases hm : m ≤ 15
  · exact (restricted_count_le _ n).trans (pointwise_le_fifteen hn hnm hm)
  rcases hnm.lt_or_eq with hlt | rfl
  · by_cases ha : 4 * n.factorization 2 + 16 ≤ 3 * m
    · refine (Higman.gWith_le_of_order_cover ?_).trans
        (small_radical_quotient_pointwise hn hnm (by omega) (by omega) (fun _ => ha))
      rintro G _ ⟨N, hN, hodd, hi⟩
      let : Group.IsSolvable N := OddOrder.feitThompson hodd
      rw [← index_eq_card]
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
        (index_dvd_of_le (le_solvableRadical N))).trans hi
    by_cases ht : n.factorization 2 ≤ 10
    · have hc := small_hall_cases (odd_oddPart hn.ne')
        ((two_pow_mul_oddPart n).le.trans hnm) ht (by omega) (by omega)
      rw [mul_comm, two_pow_mul_oddPart] at hc
      exact (Higman.gWith_le_of_order_cover fun _ hG h =>
        odd_normal_hall hn (by omega) hG h).trans hc
    · have hz : classesWith HasOddNormalSubgroupOfSmallIndex n = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
        exact ht (binary_exp_le_ten hG h)
      change (classesWith _ n).ncard ≤ _
      rw [hz, Set.ncard_empty]
      exact Nat.zero_le _
  · exact restricted_count_le _ _

/-- If a Sylow subgroup at an odd prime has index at most 1024 and its Sylow count
must be one, the full group count satisfies the comparison. -/
theorem pointwise_of_unique_odd_sylow {p a b m : ℕ} (hp : p.Prime) (ho : Odd p)
    (hb : 0 < b) (hb' : b ≤ 1024) (hpb : ¬ p ∣ b)
    (hu : ∀ d, d ∣ b → d ≡ 1 [MOD p] → d = 1) (hnm : p ^ a * b ≤ 2 ^ m) :
    g (p ^ a * b) ≤ g (2 ^ m) := by
  let : Fact p.Prime := ⟨hp⟩
  have hcover : g (p ^ a * b) = gWith HasOddNormalSubgroupOfSmallIndex (p ^ a * b) := by
    unfold g gWith
    congr 2
    ext G
    refine ⟨fun hG => ⟨hG, ?_⟩, And.left⟩
    let P : Sylow p G := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hG hpb
    have hs := hu _ (hi ▸ P.card_dvd_index) (card_sylow_modEq_one p G)
    let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hs.le
    exact ⟨P, P.normal_of_subsingleton, hP ▸ ho.pow, hi.le.trans hb'⟩
  rw [hcover]
  exact odd_normal_subgroup_pointwise (Nat.mul_pos (pow_pos hp.pos _) hb) hnm

/-- Every power of an odd prime larger than its cofactor preserves the
comparison when that cofactor is at most 1024. -/
theorem pointwise_of_odd_prime_power {p a b m : ℕ} (hp : p.Prime) (ho : Odd p)
    (hb : 0 < b) (hb' : b ≤ 1024) (hbp : b < p) (hnm : p ^ a * b ≤ 2 ^ m) :
    g (p ^ a * b) ≤ g (2 ^ m) := by
  apply pointwise_of_unique_odd_sylow hp ho hb hb'
    (fun h => hbp.not_ge (Nat.le_of_dvd hb h)) _ hnm
  intro d hd hm
  have hdp := (Nat.le_of_dvd hb hd).trans_lt hbp
  change d % p = 1 % p at hm
  rwa [Nat.mod_eq_of_lt hdp, Nat.mod_eq_of_lt hp.one_lt] at hm

end Erdos1160

/-- info: 'Erdos1160.odd_normal_subgroup_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_normal_subgroup_pointwise

/-- info: 'Erdos1160.pointwise_of_unique_odd_sylow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_unique_odd_sylow
