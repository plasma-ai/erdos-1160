module

public import Erdos1160.FivePrimeFactorSimpleOrders
import all Erdos1160.FivePrimeFactorSimpleOrders
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.MixedPrimeSquareSylowCounts
import Erdos1160.Order3444Solvable
import Erdos1160.Order1716Count
import Erdos1160.Order1092Count
import Erdos1160.Order660Count
import Erdos1160.OrderOneHundredEighty
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderTwoHundredSixtyFour
import Erdos1160.OrderThreeHundred
import Erdos1160.OrderFourHundredTwenty
import Erdos1160.OrderSixHundredTwelve
import Erdos1160.OrderSevenHundredSixty
import Erdos1160.PrimeSquareMixedTransferCounts
import Erdos1160.SixtyPrimeSylowFive
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # An unconditional type census for every five-factor simple order -/

@[expose] public section

namespace Erdos1160

private abbrev PrimeSylowTest (p x : ℕ) : Prop :=
  p ∣ x ∨ ∃ t ∈ x.divisors, p < t ∧ 2 * t ≤ x ∧ t ≡ 1 [MOD p] ∧ ¬ (p * x / t).Coprime (p - 1)

private theorem primeSylowTest_of_simple (G : FiniteGrp.{0}) [IsSimpleGroup G] (hn : ¬ Group.IsSolvable G)
    {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (hG : Nat.card G = p * x) : PrimeSylowTest p x := by
  by_cases hd : p ∣ x
  · exact Or.inl hd
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  let N := Subgroup.normalizer (P : Set G)
  let t := Nat.card (Sylow p G)
  have ht : 0 < t := Nat.card_pos
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (by simpa only [pow_one] using hG) hd
  rw [pow_one] at hP
  have hn1 : t ≠ 1 := false_of_unique_prime_sylow hn P hP
  have hmod : t ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hcardN : Nat.card N = p * x / t := by
    rw [← hG, ← N.card_mul_index]
    change _ = _ * (Subgroup.normalizer (P : Set G)).index / t
    rw [← P.card_eq_index_normalizer, Nat.mul_div_cancel _ ht]
  have hcop : ¬ (p * x / t).Coprime (p - 1) := by
    intro h
    apply false_of_coprime_prime_sylow_normalizer hn P hP
    change (Nat.card N).Coprime (p - 1)
    rwa [hcardN]
  have hne : t ≠ x := by
    intro he
    apply hcop
    rw [he, Nat.mul_div_cancel _ hx]
    exact (Nat.coprime_self_sub_right hp.one_lt.le).mpr (by simp)
  have hdiv : t ∣ x := hidx ▸ P.card_dvd_index
  have hhalf : 2 * t ≤ x := by
    obtain ⟨u, hu⟩ := hdiv
    have hu2 : 2 ≤ u := by
      by_contra! h
      interval_cases u <;> simp_all
    exact hu ▸ (by simpa only [mul_comm t] using Nat.mul_le_mul_left t hu2)
  have hlt : p < t := by
    obtain ⟨u, hu⟩ := hmod.symm.dvd'
    have hu0 : 0 < u := by
      by_contra! h
      have hh : u = 0 := by omega
      rw [hh, mul_zero] at hu
      omega
    have hle := Nat.le_mul_of_pos_right p hu0
    omega
  exact Or.inr ⟨t, Nat.mem_divisors.mpr ⟨hdiv, hx.ne'⟩, hlt, hhalf, hmod, hcop⟩

/-- Each surviving order has a checked group count or a transfer proof of solvability. -/
def fiveFactorSimpleCandidates : Finset ℕ :=
  {120, 168, 180, 264, 300, 420, 588, 612, 660, 760, 1092, 1140, 1452, 1716, 1740, 3444}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_prime_pairs : ∀ (b : Bool) (p : Fin 12) (q : Fin 66),
    let c := if b then 8 else 12
    let n := c * p.val * q.val
    p.val.Prime → q.val.Prime → p.val ≤ q.val → 3 ≤ n.primeFactors.card →
    PrimeSylowTest p.val (c * q.val) → PrimeSylowTest q.val (c * p.val) → n ∈ fiveFactorSimpleCandidates := by
  decide +kernel

theorem mem_fiveFactorSimpleCandidates_of_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hn : ¬ Group.IsSolvable G) (hΩ : (Nat.card G).primeFactorsList.length = 5) :
    Nat.card G ∈ fiveFactorSimpleCandidates := by
  obtain ⟨c, p, q, hc, hp, hq, hpq, h1, h2, he⟩ := order_shape_of_simple_factor_length_five G hn hΩ
  have hcpos : 0 < c := by rcases hc with rfl | rfl <;> decide
  have h3 : 3 ≤ (c * p * q).primeFactors.card := by
    have hh := mt (isSolvable_of_primeFactors_card_le_two G) hn
    rw [he] at hh
    omega
  have hw := primeSylowTest_of_simple G hn hp (Nat.mul_pos hcpos hq.pos) (by rw [he]; ring)
  have hw' := primeSylowTest_of_simple G hn hq (Nat.mul_pos hcpos hp.pos) (by rw [he]; ring)
  rw [he]
  rcases hc with rfl | rfl
  · exact small_prime_pairs true ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq hpq h3 hw hw'
  · exact small_prime_pairs false ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq hpq h3 hw hw'

private theorem simple_census_of_full_count {d B : ℕ} (h : g d ≤ B) (hb : B ≤ d ^ 6) :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ d ^ 6 :=
  (Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite d)).trans (h.trans hb)

/-- The entire five-factor layer satisfies the sextic bound without any census hypothesis. -/
theorem simple_type_census_of_factor_length_five {d : ℕ} (hΩ : d.primeFactorsList.length = 5) :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ d ^ 6 := by
  classical
  by_cases h : (classesWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d).Nonempty
  · obtain ⟨_, G, ⟨rfl, hs, hnc⟩, rfl⟩ := h
    let : IsSimpleGroup G := hs
    have hn : ¬ Group.IsSolvable G := fun hh => hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hh⟩⟩
    have hmem := mem_fiveFactorSimpleCandidates_of_simple G hn hΩ
    simp only [fiveFactorSimpleCandidates, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]
      exact simple_census_of_full_count g_one_hundred_twenty_le_two_hundred_ninety_seven (by decide)
    · rw [h]
      exact simple_census_of_full_count g_one_hundred_sixty_eight_le_1400 (by decide)
    · rw [h]
      exact simple_census_of_full_count g_one_hundred_eighty_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_two_hundred_sixty_four_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_three_hundred_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_four_hundred_twenty_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_five_hundred_eighty_eight_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_six_hundred_twelve_le (by decide)
    · rw [h]
      exact simple_census_of_full_count order660_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_seven_hundred_sixty_le (by decide)
    · rw [h]
      exact simple_census_of_full_count order1092_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_order1140_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_order1452_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_order1716_le (by decide)
    · rw [h]
      exact simple_census_of_full_count g_order1740_le (by decide)
    · exact (hn (isSolvable_of_card_dvd_order3444 G (h ▸ dvd_rfl))).elim
  · change (classesWith _ d).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty]
    exact Nat.zero_le _

/-- Eight powers of the order suffice for all remaining simple type counts. -/
theorem simple_type_census_of_octic_bound
    (h : ∀ d, 6 ≤ d.primeFactorsList.length → 3 ≤ d.primeFactors.card → (8 ∣ d ∨ 12 ∣ d) →
      gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ d ^ 8) (d : ℕ) :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d ≤ d ^ (2 * d.primeFactorsList.length - 4) := by
  by_cases hd : d = 0
  · subst d
    simpa using simple_type_census_of_factor_length_le_four (d := 0) (by simp)
  by_cases hs : d.primeFactorsList.length ≤ 4
  · exact (simple_type_census_of_factor_length_le_four hs).trans (Nat.one_le_pow _ _ (by omega))
  by_cases he : d.primeFactorsList.length = 5
  · exact (simple_type_census_of_factor_length_five he).trans (Nat.pow_le_pow_right (by omega) (by omega))
  by_cases hex : (classesWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) d).Nonempty
  · obtain ⟨_, G, ⟨rfl, hg, hnc⟩, rfl⟩ := hex
    let : IsSimpleGroup G := hg
    have hn : ¬ Group.IsSolvable G := fun hh => hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hh⟩⟩
    have hpr := mt (isSolvable_of_primeFactors_card_le_two G) hn
    exact (h _ (by omega) (by omega) (eight_or_twelve_dvd_card_of_nonsolvable G hn)).trans
      (Nat.pow_le_pow_right Nat.card_pos (by omega))
  · change (classesWith _ d).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hex, Set.ncard_empty]
    exact Nat.zero_le _

end Erdos1160

/-- info: 'Erdos1160.simple_type_census_of_octic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_type_census_of_octic_bound
