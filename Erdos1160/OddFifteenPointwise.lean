module

public import Erdos1160.OddOrderPointwise
public import Erdos1160.SmallExponents
import all Erdos1160.FinitePrimePowerRemainder
import all Erdos1160.OddMixedPointwiseMiddle
import all Erdos1160.OddPrimePowerPointwise
import Erdos1160.HigmanClassTwoCount
import Erdos1160.OrderEightyOneCount
import Erdos1160.OrderTwentySeven
import Erdos1160.OrderTwoHundredFortyThree
import Erdos1160.PointwiseSix
import Erdos1160.PrimeCubeCount
import Erdos1160.SmallChiefFactorExtensionCount
import Erdos1160.SolvableChiefFactor
import OddOrder.FeitThompson

/-!
# The pointwise comparison for odd orders through exponent fifteen

For exponents seven through fourteen, extract arithmetic bounds from the
chief-factor recurrence and the existing prime-power counts. At exponent
fifteen the chief-factor envelope handles ternary valuation at most six.
At valuation seven the cofactor is at most thirteen, and the mixed-order
envelope fits the sum of the Higman lower counts in ranks nine and ten.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private theorem g_eq_solvable_of_odd {n : ℕ} (ho : Odd n) :
    g n = gWith (fun G => Group.IsSolvable G) n := by
  unfold g gWith
  congr 2
  ext G
  exact ⟨fun h => ⟨h, OddOrder.feitThompson (G := G) (h.symm ▸ ho)⟩, And.left⟩

private def higmanRankLower (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  (2 ^ (k * D) - 2 ^ k * 2 ^ ((k - 1) * D)) / (Higman.glCard d * Higman.glCard k)

open Classical Higman in
private theorem higmanRankLower_le_image (d k : ℕ) :
    higmanRankLower d k ≤ ((spanning d k).image (hclass d k)).card := by
  classical
  have hfib := card_le_mul_card_image (f := hclass d k) (spanning d k)
    (n := glCard d * glCard k) (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact card_fiber_le d k b hb)
  have htotal : #(univ : Finset (Idx d → Fin k → ZMod 2)) = 2 ^ (k * (d * (d + 1) / 2)) := by
    rw [card_univ, Fintype.card_pi]
    simp [prod_const, ← pow_mul, card_idx]
  have hnon := card_not_spanning_le d k
  rw [card_idx] at hnon
  have hsplit := card_sdiff_add_card_eq_card (subset_univ (spanning d k))
  have h := Nat.sub_le_iff_le_add.mpr <| calc
    _ = #(univ \ spanning d k) + #(spanning d k) := htotal.symm.trans hsplit.symm
    _ ≤ _ := (Nat.add_le_add hnon hfib).trans_eq (Nat.add_comm _ _)
  let : Finite (AddAut (Fin d → ZMod 2)) := finite_addAut d
  let : Finite (AddAut (Fin k → ZMod 2)) := finite_addAut k
  have hd : 0 < glCard d := (card_addAut_eq_glCard d) ▸ Nat.card_pos
  have hk : 0 < glCard k := (card_addAut_eq_glCard k) ▸ Nat.card_pos
  unfold higmanRankLower
  exact (Nat.div_le_div_right h).trans_eq (by rw [Nat.mul_comm, Nat.mul_div_cancel _ (Nat.mul_pos hd hk)])

private def fifteenHigmanLower : ℕ := higmanRankLower 9 6 + higmanRankLower 10 5

open Higman in
private theorem fifteenHigmanLower_le : fifteenHigmanLower ≤ g (2 ^ 15) := by
  classical
  let F (d : ℕ) := ((spanning d (15 - d)).image (hclass d (15 - d))).card
  have h₉ := higmanRankLower_le_image 9 6
  have h₁₀ := higmanRankLower_le_image 10 5
  calc
    _ ≤ F 9 + F 10 := Nat.add_le_add h₉ h₁₀
    _ = ∑ d ∈ ({9, 10} : Finset ℕ), F d := by simp
    _ ≤ ∑ d ∈ range 16, F d :=
      sum_le_sum_of_subset (fun d hd => by
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl <;> decide)
    _ = gWith (fun G => HasCentralElementarySquares G) (2 ^ 15) :=
      (central_elementary_square_count_eq_sum 15).symm
    _ ≤ _ := Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)

set_option exponentiation.threshold 6300 in
private theorem fifteenHigmanLower_real : (2 : ℝ) ^ (6269 / 40 : ℝ) ≤ g (2 ^ 15) := by
  have hpow : (2 : ℕ) ^ 6269 ≤ fifteenHigmanLower ^ 40 := by decide +kernel
  have hpos : 0 < fifteenHigmanLower := by decide +kernel
  have hlog : Real.logb 2 ((2 : ℝ) ^ (6269 : ℕ)) ≤
      Real.logb 2 ((fifteenHigmanLower : ℝ) ^ (40 : ℕ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpow)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  norm_num at hlog
  have h := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hpos : (0 : ℝ) < fifteenHigmanLower)).mp
    (show (6269 / 40 : ℝ) ≤ Real.logb 2 fifteenHigmanLower by linarith only [hlog])
  exact h.trans (by exact_mod_cast fifteenHigmanLower_le)

private theorem fifteen_finish {n : ℕ} (h : (g n : ℝ) ≤ (2 : ℝ) ^ (6269 / 40 : ℝ)) :
    g n ≤ g (2 ^ 15) := by
  exact_mod_cast h.trans fifteenHigmanLower_real

set_option maxRecDepth 2048 in
private theorem fifteen_chief_bits :
    ∀ (a : Fin 7) (k : Fin 10), k.val ≤ a + oddMixedCofactorMultiplicity 15 a →
      oddMixedChiefBits 15 a k ≤ 6269 / 40 := by
  decide +kernel

set_option exponentiation.threshold 850 in
private theorem fifteen_mixed_edge {n : ℕ} (hn : Odd n) (ha : n.factorization 3 = 7)
    (hq : ordCompl[3] n ≤ 13) :
    oddOrderEnvelope (oddOrderThreeMass n) (oddOrderOtherMass n) ≤ 6269 / 40 := by
  have hlog : Real.logb 2 (ordCompl[3] n : ℕ) ≤ 840 / 227 := by
    have hpow := (Nat.pow_le_pow_left hq 227).trans (by decide : (13 : ℕ) ^ 227 ≤ 2 ^ 840)
    simpa only [Nat.cast_ofNat] using
      logb_two_nat_le_of_pow_le (by decide) (Nat.ordCompl_pos 3 hn.pos.ne') hpow
  have hU : 0 ≤ (7 : ℝ) * Real.logb 2 3 := by
    exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by norm_num))
  have hV : 0 ≤ Real.logb 2 (ordCompl[3] n : ℕ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.ordCompl_pos 3 hn.pos.ne')
  have hmass : oddOrderThreeMass n = 7 * Real.logb 2 3 := by
    simp only [oddOrderThreeMass, ha, Nat.cast_ofNat]
  rw [hmass, oddOrderOtherMass]
  refine (oddOrderEnvelope_mono hU hV (mul_le_mul_of_nonneg_left logb_two_three_le
    (by norm_num : (0 : ℝ) ≤ 7)) hlog).trans ?_
  norm_num [oddOrderEnvelope, oddOrderLogThreeLower, oddOrderLogFiveLower]

private theorem g_mixed_odd_le_fifteen_budget {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hmixed : ¬ IsPrimePow n) (hnm : n ≤ 2 ^ 15) :
    (g n : ℝ) ≤ (2 : ℝ) ^ (6269 / 40 : ℝ) := by
  let a := n.factorization 3
  let q := ordCompl[3] n
  let b := oddMixedCofactorMultiplicity 15 a
  let k := n.primeFactorsList.length
  have hq : 0 < q := Nat.ordCompl_pos 3 hodd.pos.ne'
  have hq₁ : q ≠ 1 := fun h =>
    hmixed ((exists_ordCompl_eq_one_iff_isPrimePow (by omega : n ≠ 1)).mpr ⟨3, Nat.prime_three, h⟩)
  have hq₅ : 5 ≤ q := (five_le_cofactor_prime hodd (Nat.minFac_prime hq₁) (Nat.minFac_dvd q)).trans
    (Nat.le_of_dvd hq (Nat.minFac_dvd q))
  have hprod : 3 ^ a * q = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hcap : q ≤ 2 ^ 15 / 3 ^ a :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm, hprod]; exact hnm)
  have ha : a ≤ 7 := by
    by_contra! ha
    have hpow : (3 : ℕ) ^ 8 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    exact (by decide : ¬ (3 : ℕ) ^ 8 * 5 ≤ 2 ^ 15)
      ((Nat.mul_le_mul hpow hq₅).trans (hprod ▸ hnm))
  let hsolvable (G : FiniteGrp.{0}) (ho : Odd (Nat.card G)) : Group.IsSolvable G :=
    OddOrder.feitThompson (G := G) ho
  rcases ha.lt_or_eq with ha | ha
  · have hb₁ : 1 ≤ b := Nat.le_log_of_pow_le (by decide) (by simpa using hq₅.trans hcap)
    have hb : q.primeFactorsList.length ≤ b := by
      apply Nat.le_log_of_pow_le (by decide)
      refine le_trans ?_ hcap
      have h := List.pow_length_le_prod q.primeFactorsList 5 fun p hp =>
        five_le_cofactor_prime hodd (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
      exact h.trans_eq (Nat.prod_primeFactorsList hq.ne')
    have hkb : k ≤ a + b := by
      have h := (Nat.perm_primeFactorsList_mul (pow_ne_zero a (by decide : (3 : ℕ) ≠ 0)) hq.ne').length_eq
      rw [hprod, List.length_append, Nat.prime_three.primeFactorsList_pow, List.length_replicate] at h
      exact h.le.trans (Nat.add_le_add_left hb a)
    have hk : k < 10 := by
      have hp := List.pow_length_le_prod n.primeFactorsList 3 fun p hp => by
        have hp' := (Nat.prime_of_mem_primeFactorsList hp).two_le
        have hp₂ : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactorsList hp)
        omega
      have h := hp.trans_eq (Nat.prod_primeFactorsList hodd.pos.ne')
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (h.trans_lt (hnm.trans_lt (by decide)))
    rw [g_eq_solvable_of_odd hodd]
    refine (oddMixedChiefBits_bound hodd hnm hb hb₁).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hbits : oddMixedChiefBits 15 (n.factorization 3) n.primeFactorsList.length ≤
        (6269 / 40 : ℚ) := fifteen_chief_bits ⟨a, ha⟩ ⟨k, hk⟩ hkb
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hbits
  · have hq₁₃ : q ≤ 13 := by
      have hqodd : Odd q := (Nat.odd_mul.mp (hprod.symm ▸ hodd)).2
      rw [ha] at hcap
      norm_num at hcap
      obtain ⟨t, ht⟩ := hqodd
      omega
    have hcount := mixedOddOrderCountBound_of_relator_fibers hsolvable
      oddElementaryRelatorFiberBound n hn hodd hmixed
    exact hcount.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (fifteen_mixed_edge hodd ha hq₁₃))

set_option maxRecDepth 2048 in
private theorem fifteen_ternary_certificate :
    ∀ e : Fin 10, ternaryCountCap e.val ≤ 2 ^ 156 := by
  decide +kernel

private theorem g_odd_prime_pow_le_fifteen_budget {p e : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hpm : p ^ e ≤ 2 ^ 15) : (g (p ^ e) : ℝ) ≤ (2 : ℝ) ^ (6269 / 40 : ℝ) := by
  by_cases hp₅ : 5 ≤ p
  · have hL : (2 : ℝ) ≤ Real.logb 2 p := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
      norm_num
      exact_mod_cast (show 4 ≤ p by omega)
    have hL₂ : (24 : ℝ) / 6 ≤ Real.logb 2 (p : ℝ) ^ 2 := calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL 2
    refine prime_pow_le_of_exponent hp ((prime_pow_cubic_exponent_le hp hpm
      (by norm_num) hL₂).trans ?_)
    norm_num
  · have hp_ne : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have hp_eq : p = 3 := by omega
    subst p
    have he : e < 10 := by
      by_contra! he
      exact (by decide : ¬ (3 : ℕ) ^ 10 ≤ 2 ^ 15)
        ((Nat.pow_le_pow_right (by decide) he).trans hpm)
    calc
      _ ≤ (2 : ℝ) ^ (156 : ℕ) := by
        exact_mod_cast (g_three_pow_le_ternaryCountCap e).trans (fifteen_ternary_certificate ⟨e, he⟩)
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

private theorem g_odd_le_fifteen_budget {n : ℕ} (hodd : Odd n) (hnm : n ≤ 2 ^ 15) :
    (g n : ℝ) ≤ (2 : ℝ) ^ (6269 / 40 : ℝ) := by
  by_cases hn : n = 1
  · rw [hn, g_one, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  by_cases hp : IsPrimePow n
  · obtain ⟨p, e, hprime, he, rfl⟩ := (isPrimePow_nat_iff n).mp hp
    have hp2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ dvd_pow_self p he.ne')
    exact g_odd_prime_pow_le_fifteen_budget hprime (by have := hprime.two_le; omega) hnm
  · exact g_mixed_odd_le_fifteen_budget (by have := hodd.pos; omega) hodd hp hnm

/-- Every odd order up to `2^15` satisfies the pointwise comparison. -/
theorem g_odd_le_g_two_pow_fifteen {n : ℕ} (hodd : Odd n) (hnm : n ≤ 2 ^ 15) :
    g n ≤ g (2 ^ 15) :=
  fifteen_finish (g_odd_le_fifteen_budget hodd hnm)

/-- The finite prefix through exponent fourteen suffices for the odd part
of the pointwise comparison at every exponent from eleven onward. -/
theorem g_odd_le_g_two_pow_of_finitePointwise (hfinite : FinitePointwise 15) {n m : ℕ}
    (hm : 11 ≤ m) (hodd : Odd n) (hnm : n < 2 ^ m) : g n ≤ g (2 ^ m) := by
  by_cases h₁₅ : m < 15
  · exact hfinite m hm h₁₅ n hodd.pos hnm
  by_cases h₁₆ : 16 ≤ m
  · exact g_odd_le_g_two_pow_of_sixteen_le hodd hnm.le h₁₆
  have hm' : m = 15 := by omega
  subst m
  exact g_odd_le_g_two_pow_fifteen hodd hnm.le


/-- At odd quotient order, a chief factor of order three has one action. -/
private def earlyOddChiefCost (d q : ℕ) : ℕ :=
  (if d = 3 then 1 else q) * d ^ (q.factorization d.minFac + 1).choose 2

private theorem earlyOddChiefCost_bound :
    ElementaryChiefFactorQuotientBounds
      (fun Q => Group.IsSolvable Q ∧ Odd (Nat.card Q)) earlyOddChiefCost := by
  intro p r q hp hr Q hQ hQ'
  by_cases h₃ : p ^ r = 3
  · have hdvd : p ∣ 3 := h₃ ▸ dvd_pow_self p hr.ne'
    have hp₃ : p = 3 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hdvd
    subst p
    have hr₁ : r = 1 := Nat.pow_right_injective (by decide : 1 < 3)
      (h₃.trans (pow_one 3).symm)
    subst r
    have h := gWith_elementary_three_extension_le_of_irreducible_action Q
    have htwo : q.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hQ ▸ hQ'.2).not_two_dvd_nat
    rw [hQ, htwo] at h
    simpa only [earlyOddChiefCost, pow_one, ite_true, one_mul, pow_zero,
      Nat.prime_three.minFac_eq] using h
  · have h := gWith_elementary_abelian_extension_le_of_irreducible_action p r Q
    rw [hQ] at h
    simpa only [earlyOddChiefCost, ite_eq_right h₃, hp.out.pow_minFac hr.ne', pow_mul] using h

private theorem gWith_odd_solvable_le_chief_sum {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    gWith (fun G => Group.IsSolvable G) n ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
      gWith (fun Q => Group.IsSolvable Q ∧ Odd (Nat.card Q)) (n / d) *
        earlyOddChiefCost d (n / d) := by
  refine gWith_le_sum_elementary_chief_factors_of_fixed_bounds _ _ _ earlyOddChiefCost_bound n
    (by omega) ?_
  intro E hE hsolvable
  let : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (hE.symm ▸ hn)
  let : Group.IsSolvable E := hsolvable
  obtain ⟨N, p, r, hN, _, _, hmin, hp, hr, hcard, he⟩ :=
    exists_minimal_normal_elementary_abelian (⊤ : Subgroup E) top_ne_bot
  let : N.Normal := hN
  have hprod : Nat.card N * Nat.card (E ⧸ N) = n := by
    rw [← N.index_eq_card, N.card_mul_index, hE]
  exact ⟨N, p, r, hN, hp, hr, hcard, he, hmin,
    inferInstanceAs (Group.IsSolvable (E ⧸ N)), (Nat.odd_mul.mp (hprod.symm ▸ ho)).2⟩

private def earlyOddChiefDivisors (n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p => (Icc 1 (padicValNat p n)).image fun r => p ^ r

private theorem earlyOddChiefDivisors_eq (n : ℕ) :
    earlyOddChiefDivisors n = n.divisors.filter IsPrimePow := by
  ext d
  simp only [earlyOddChiefDivisors, mem_biUnion, mem_image, mem_Icc, mem_filter]
  constructor
  · rintro ⟨p, hp, r, ⟨hr, hvaluation⟩, rfl⟩
    obtain ⟨hp', _, hn⟩ := Nat.mem_primeFactors.mp hp
    have hdvd := (hp'.pow_dvd_iff_le_factorization hn).mpr (by
      simpa only [Nat.factorization_def n hp'] using hvaluation)
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      (isPrimePow_nat_iff _).mpr ⟨p, r, hp', by omega, rfl⟩⟩
  · rintro ⟨hd, hdprime⟩
    obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff _).mp hdprime
    obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
    have hpmem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hr.ne').trans hdvd, hn⟩
    have hvaluation := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
    rw [Nat.factorization_def n hp] at hvaluation
    exact ⟨p, hpmem, r, ⟨by omega, hvaluation⟩, rfl⟩

private def earlyOddChiefBase (n : ℕ) : Option ℕ :=
  if n = 1 then some 1
  else if n = 25 then some 5
  else if n = 27 then some 5
  else if n = 81 then some 15
  else if n = 125 then some 130
  else if n = 243 then some 16095
  else if n = 625 then some (5 ^ 10)
  else if n = 729 then some 25761071034
  else if n = 2187 then some 386732176451115705
  else if n = 6561 then some 1833032861906530276660035780
  else if n = 3125 then some (5 ^ 20)
  else none

private theorem earlyOddChiefBase_bound {n z : ℕ} (h : earlyOddChiefBase n = some z) :
    g n ≤ z := by
  unfold earlyOddChiefBase at h
  split at h
  · next he =>
    subst n
    exact g_one.le.trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (PrimePresentation.g_prime_pow_le (p := 5) (n := 2)).trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    exact g_twenty_seven_le_five.trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    exact g_eighty_one_le_15.trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    exact g_one_hundred_twenty_five_le.trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    exact g_order243_le.trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (PrimePresentation.g_prime_pow_le (p := 5) (n := 4)).trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    exact g_seven_hundred_twenty_nine_le.trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    exact g_order2187_le.trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    exact Order6561.order6561_count_le.trans_eq (Option.some.inj h)
  split at h
  · next he =>
    subst n
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (PrimePresentation.g_prime_pow_le (p := 5) (n := 5)).trans_eq (Option.some.inj h)
  · contradiction

private def earlyOddChiefCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    match earlyOddChiefBase n with
    | some z => z
    | none =>
      ∑ d ∈ earlyOddChiefDivisors n,
        let q := n / d
        earlyOddChiefCount fuel q * ((if d = 3 then 1 else q) * d ^ (padicValNat d.minFac q + 1).choose 2)

private theorem g_le_earlyOddChiefCount (fuel n : ℕ) (ho : Odd n) (hn : n ≤ 2 ^ fuel) :
    g n ≤ earlyOddChiefCount fuel n := by
  induction fuel generalizing n with
  | zero =>
    rw [pow_zero] at hn
    have h₁ : n = 1 := by have := ho.pos; omega
    subst n
    exact g_one.le
  | succ fuel ih =>
    rw [earlyOddChiefCount]
    cases hbase : earlyOddChiefBase n with
    | some z => exact earlyOddChiefBase_bound hbase
    | none =>
      have h₁ : 1 < n := by
        have hne : n ≠ 1 := by intro he; subst n; simp [earlyOddChiefBase] at hbase
        have := ho.pos
        omega
      rw [g_eq_solvable_of_odd ho]
      have hrec := gWith_odd_solvable_le_chief_sum h₁ ho
      rw [← earlyOddChiefDivisors_eq] at hrec
      refine hrec.trans (sum_le_sum fun d hd => ?_)
      rw [earlyOddChiefDivisors_eq] at hd
      obtain ⟨hddiv, hdprime⟩ := mem_filter.mp hd
      have hd₁ := hdprime.one_lt
      have hdvd := Nat.dvd_of_mem_divisors hddiv
      have hodd := (Nat.odd_mul.mp ((Nat.mul_div_cancel' hdvd).symm ▸ ho)).2
      have hq : n / d ≤ 2 ^ fuel := by
        apply Nat.div_le_of_le_mul
        calc
          n ≤ 2 ^ (fuel + 1) := hn
          _ = 2 * 2 ^ fuel := pow_succ' _ _
          _ ≤ d * 2 ^ fuel := Nat.mul_le_mul_right _ (by omega)
      dsimp only
      rw [earlyOddChiefCost, Nat.factorization_def (n / d) (Nat.minFac_prime hd₁.ne')]
      exact Nat.mul_le_mul_right _ ((Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
        (classes_finite (n / d))).trans (ih _ hodd hq))

/-- The odd-order count cap at each comparison exponent from eleven through fourteen. -/
def earlyOddBudget (m : ℕ) : ℕ :=
  if m = 11 then 2 ^ 50 else if m = 12 then 2 ^ 69 else if m = 13 then 2 ^ 94 else 2 ^ 122

private def earlyOddChiefEnvelope (n : ℕ) : ℕ :=
  let k := n.primeFactorsList.length
  k.factorial * (∏ i ∈ range k, n / 3 ^ (i + 1)) * chiefFactorWeight n

private def earlyOddChiefCheck (m n : ℕ) : Bool :=
  decide (earlyOddChiefEnvelope n ≤ earlyOddBudget m) ||
    decide (earlyOddChiefCount m n ≤ earlyOddBudget m)

/-- The first cutoff used for each block of 1024 odd orders. -/
private def earlyOddChunkExponent (chunk : ℕ) : ℕ :=
  if chunk = 0 then 11 else if chunk = 1 then 12 else if chunk < 4 then 13 else 14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem earlyOddChiefCertificate (chunk : ℕ) (hchunk : chunk < 8) :
    (List.range 1024).all (fun i =>
      earlyOddChiefCheck (earlyOddChunkExponent chunk) (2 * (1024 * chunk + i) + 1)) = true := by
  interval_cases chunk <;> decide +kernel

/-- The odd-order counts through the dyadic cutoff satisfy the budget
at exponents eleven through fourteen. -/
theorem g_odd_le_earlyOddBudget {n m : ℕ} (hodd : Odd n) (hnm : n ≤ 2 ^ m)
    (hm : 11 ≤ m) (hm' : m ≤ 14) : g n ≤ earlyOddBudget m := by
  obtain ⟨i, hi⟩ := hodd
  have hn : n = 2 * i + 1 := by omega
  let chunk := i / 1024
  let offset := i % 1024
  have hsplit : 1024 * chunk + offset = i := Nat.div_add_mod i 1024
  have hoffset : offset < 1024 := Nat.mod_lt _ (by decide)
  have hchunk : chunk < 8 := by
    have hpow : (2 : ℕ) ^ m ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hm'
    have h := hnm.trans hpow
    norm_num at h
    omega
  have hcm : earlyOddChunkExponent chunk ≤ m := by
    interval_cases chunk <;> interval_cases m <;>
      norm_num [earlyOddChunkExponent] at * <;> omega
  have hcut : n ≤ 2 ^ earlyOddChunkExponent chunk := by
    interval_cases chunk <;> norm_num [earlyOddChunkExponent] <;> omega
  have hcert := List.all_eq_true.mp (earlyOddChiefCertificate chunk hchunk) offset
    (List.mem_range.mpr hoffset)
  rw [hsplit, ← hn] at hcert
  have hcap : g n ≤ earlyOddBudget (earlyOddChunkExponent chunk) := by
    have ho : Odd n := ⟨i, hi⟩
    simp only [earlyOddChiefCheck, Bool.or_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with h | h
    · rw [g_eq_solvable_of_odd ho]
      exact (gWith_solvable_le_odd_chief_envelope ho).trans h
    · exact (g_le_earlyOddChiefCount _ _ ho hcut).trans h
  have hbudget : earlyOddBudget (earlyOddChunkExponent chunk) ≤ earlyOddBudget m := by
    interval_cases chunk <;> interval_cases m <;>
      first | decide +kernel | norm_num [earlyOddChunkExponent] at hcm
  exact hcap.trans hbudget

/-- Every odd order up to the dyadic cutoff satisfies the pointwise
comparison at exponents eleven through fourteen. -/
theorem g_odd_le_g_two_pow_early {n m : ℕ} (hodd : Odd n) (hnm : n ≤ 2 ^ m)
    (hm : 11 ≤ m) (hm' : m ≤ 14) : g n ≤ g (2 ^ m) := by
  have hbudget : earlyOddBudget m ≤ Higman.higmanLowerBoundEval m := by
    interval_cases m <;> decide +kernel
  exact (g_odd_le_earlyOddBudget hodd hnm hm hm').trans
    (hbudget.trans (Higman.higmanLowerBoundEval_le m))

/-- Every odd order up to the dyadic cutoff satisfies the pointwise comparison
from exponent eleven onward. -/
theorem g_odd_le_g_two_pow_of_eleven_le {n m : ℕ}
    (hodd : Odd n) (hnm : n ≤ 2 ^ m) (hm : 11 ≤ m) : g n ≤ g (2 ^ m) := by
  by_cases hm₁₄ : m ≤ 14
  · exact g_odd_le_g_two_pow_early hodd hnm hm hm₁₄
  by_cases hm₁₅ : m = 15
  · subst m
    exact g_odd_le_g_two_pow_fifteen hodd hnm
  exact g_odd_le_g_two_pow_of_sixteen_le hodd hnm (by omega)

private def smallOddChiefBudget (m : ℕ) : ℕ :=
  if m = 7 then 310 else if m = 8 then 20000 else if m = 9 then 2 ^ 22 else 2 ^ 35

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem smallOddChiefCertificate (m : ℕ) (h₇ : 7 ≤ m) (h₁₀ : m ≤ 10) :
    (List.range (2 ^ (m - 1))).all (fun i =>
      decide (earlyOddChiefCount m (2 * i + 1) ≤ smallOddChiefBudget m)) = true := by
  interval_cases m <;> decide +kernel

private theorem g_odd_le_smallOddChiefBudget {n m : ℕ} (hodd : Odd n) (hnm : n ≤ 2 ^ m)
    (h₇ : 7 ≤ m) (h₁₀ : m ≤ 10) : g n ≤ smallOddChiefBudget m := by
  obtain ⟨i, hi⟩ := hodd
  have hn : n = 2 * i + 1 := by omega
  have hmpos : 1 ≤ m := by omega
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hmpos]
    rw [pow_succ']
  have hi' : i ∈ List.range (2 ^ (m - 1)) := by
    apply List.mem_range.mpr
    rw [hn, hpow] at hnm
    omega
  have hcert := of_decide_eq_true (List.all_eq_true.mp (smallOddChiefCertificate m h₇ h₁₀) i hi')
  rw [← hn] at hcert
  exact (g_le_earlyOddChiefCount m n ⟨i, hi⟩ hnm).trans hcert

private theorem g_odd_le_g_two_pow_of_small_cutoff {n m : ℕ} (hodd : Odd n) (hnm : n ≤ 2 ^ m)
    (h₇ : 7 ≤ m) (h₁₀ : m ≤ 10) : g n ≤ g (2 ^ m) := by
  have hbudget : smallOddChiefBudget m ≤ Higman.higmanLowerBoundEval m := by
    interval_cases m <;> decide +kernel
  exact (g_odd_le_smallOddChiefBudget hodd hnm h₇ h₁₀).trans
    (hbudget.trans (Higman.higmanLowerBoundEval_le m))

/-- At every dyadic cutoff, each odd order below it has at most as many
isomorphism classes as the power of two. -/
theorem g_odd_le_g_two_pow {n m : ℕ} (hodd : Odd n) (hnm : n ≤ 2 ^ m) :
    g n ≤ g (2 ^ m) := by
  by_cases hm₆ : m ≤ 6
  · exact pointwise_le_six hodd.pos hnm hm₆
  by_cases hm₁₀ : m ≤ 10
  · exact g_odd_le_g_two_pow_of_small_cutoff hodd hnm (by omega) hm₁₀
  exact g_odd_le_g_two_pow_of_eleven_le hodd hnm (by omega)

/-- The pointwise comparison for odd orders at every dyadic cutoff, with
Horn's table supplying the counts below exponent eleven. -/
theorem g_odd_le_g_two_pow_of_horn (hhorn : HornCounts) {n m : ℕ}
    (hodd : Odd n) (hnm : n ≤ 2 ^ m) : g n ≤ g (2 ^ m) := by
  by_cases hm₁₀ : m ≤ 10
  · exact pointwise_of_horn hhorn hm₁₀ hodd.pos hnm
  exact g_odd_le_g_two_pow_of_eleven_le hodd hnm (by omega)

end Erdos1160

/-- info: 'Erdos1160.g_odd_le_g_two_pow_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_odd_le_g_two_pow_fifteen

/-- info: 'Erdos1160.g_odd_le_g_two_pow_of_finitePointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_odd_le_g_two_pow_of_finitePointwise

/-- info: 'Erdos1160.g_odd_le_g_two_pow_of_eleven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_odd_le_g_two_pow_of_eleven_le

/-- info: 'Erdos1160.g_odd_le_g_two_pow_of_horn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_odd_le_g_two_pow_of_horn

/-- info: 'Erdos1160.g_odd_le_g_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_odd_le_g_two_pow
