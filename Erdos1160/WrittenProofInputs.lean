module

public import Erdos1160.CumulativeFifteen
public import Erdos1160.FiveFactorPointwise
public import Erdos1160.IntervalChiefTable
public import Erdos1160.NineFifteen
public import Erdos1160.OddParts
public import Erdos1160.OddTwentyOneInterval
public import Erdos1160.OddTwentySevenInterval
public import Erdos1160.PowerMonotone
public import Erdos1160.PrimeBinaryInterval
public import Erdos1160.PrimeSquareBinaryInterval
public import Erdos1160.SmallCofactorTransfer
public import Erdos1160.SolvableInterval

/-!
# Inputs from the written proof

Lean proves the pointwise comparison at every exponent up to `15`. Each definition below
states what one section of the written proof establishes at a larger exponent, as a
proposition. With the five odd-part bounds from exponent `331` in `Erdos1160.Hypotheses`,
they give the pointwise comparison at every exponent.
-/

@[expose] public section

namespace Erdos1160

/-! ## Orders in the open dyadic intervals -/

/-- Orders covered by the action on cosets of a Sylow two-subgroup. -/
def PrimeBinaryOrder (n : ℕ) : Prop :=
  ∃ a p : ℕ, p.Prime ∧ p ≠ 2 ∧ n = 2 ^ a * p ∧ a ≤ 15

/-- Only these orders need a separate comparison. The prime factors are counted with
multiplicity. -/
structure IntervalOrder (m n : ℕ) : Prop where
  lower : 2 ^ (m - 1) < n
  upper : n < 2 ^ m
  factors : 6 ≤ n.primeFactorsList.length
  divisor : 12 ∣ n ∨ 32 ∣ n ∨ 56 ∣ n ∨ 80 ∣ n
  transfer : ¬ SmallCofactorTransfer n
  prime : ¬ PrimeBinaryOrder n
  nineFifteen : m ≤ 18 → ¬ (oddPart n = 9 ∨ oddPart n = 15)
  twentyOneOrTwentySeven : ¬ ∃ a u : ℕ, a ≤ 13 ∧ (u = 21 ∨ u = 27) ∧ n = 2 ^ a * u
  square : m ≤ 18 → ¬ ∃ a p : ℕ, p.Prime ∧ p ≠ 2 ∧ n = 2 ^ a * p ^ 2
  product : ¬ ∃ a u : ℕ, a ≤ 12 ∧ u ∈ SolvableInterval.primeProducts ∧ n = 2 ^ a * u
  chief : ¬ ChiefComparison m n
  simple : 4 * n.factorization 2 + 12 ≤ 3 * m → (m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m) →
    ∃ s, s ∣ n ∧ PossibleSimpleOrder s
  socle : 4 * n.factorization 2 + 12 ≤ 3 * m → (m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m) →
    ∃ d, d ∣ n ∧ 1024 < d ∧ 2 < d.primeFactors.card ∧ ∀ S, ¬ SingleSocleBound d S

/-- The orders in the chief factor table need no further comparison. -/
theorem IntervalOrder.not_mem_chief_table {m n : ℕ} (h : IntervalOrder m n) (S : Finset ℕ) :
    (m, n, S) ∉ ChiefFactors.intervals :=
  fun hx => h.chief (ChiefFactors.comparison_of_check (ChiefFactors.checked (m, n, S) hx))

/-- The remaining orders in the three open intervals with odd part below 64. -/
def smallOddPartOrders : Finset ℕ :=
  {46080, 64512, 92160, 129024, 184320, 196608, 258048}

private def smallOddPartCheck (m : ℕ) : Prop :=
  ∀ a : Fin 18, ∀ u : Fin 64, ¬ 2 ∣ u.val →
    let n := 2 ^ a.val * u.val
    2 ^ (m - 1) < n → n < 2 ^ m →
      n ∈ smallOddPartOrders ∨
      (u.val.Prime ∧ u.val ≠ 2 ∧ a.val ≤ 15) ∨
      (u.val = 9 ∨ u.val = 15) ∨ (a.val ≤ 13 ∧ (u.val = 21 ∨ u.val = 27)) ∨
      u.val = 25 ∨ u.val = 49 ∨ (a.val ≤ 12 ∧ u.val ∈ SolvableInterval.primeProducts)

private instance (m : ℕ) : Decidable (smallOddPartCheck m) := by
  unfold smallOddPartCheck
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem IntervalOrder.mem_smallOddPartOrders {m n : ℕ} (h : IntervalOrder m n)
    (hm : 16 ≤ m) (hm' : m ≤ 18) (ho : oddPart n < 64) : n ∈ smallOddPartOrders := by
  have check : smallOddPartCheck m := by interval_cases m <;> decide +kernel
  have hn : 0 < n := (Nat.two_pow_pos _).trans h.lower
  have ha : n.factorization 2 < 18 := by
    apply (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    exact lt_of_le_of_lt (Nat.le_of_dvd hn (Nat.ordProj_dvd n 2))
      (h.upper.trans_le (Nat.pow_le_pow_right Nat.two_pos hm'))
  have ho₂ : ¬ 2 ∣ oddPart n := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  have ht := check ⟨_, ha⟩ ⟨_, ho⟩ ho₂
  dsimp only at ht
  rw [two_pow_mul_oddPart] at ht
  rcases ht h.lower h.upper with hmem | ⟨hp, hp₂, h15⟩ | hq | ⟨h13, hu⟩ | hq | hq |
      ⟨h12, hu⟩
  · exact hmem
  · exact (h.prime ⟨_, _, hp, hp₂, (two_pow_mul_oddPart n).symm, h15⟩).elim
  · exact (h.nineFifteen hm' hq).elim
  · exact (h.twentyOneOrTwentySeven ⟨_, _, h13, hu, (two_pow_mul_oddPart n).symm⟩).elim
  · exact (h.square hm' ⟨n.factorization 2, 5, by decide, by decide,
      by rw [show (5 : ℕ) ^ 2 = 25 by decide, ← hq, two_pow_mul_oddPart]⟩).elim
  · exact (h.square hm' ⟨n.factorization 2, 7, by decide, by decide,
      by rw [show (7 : ℕ) ^ 2 = 49 by decide, ← hq, two_pow_mul_oddPart]⟩).elim
  · exact (h.product ⟨_, _, h12, hu, (two_pow_mul_oddPart n).symm⟩).elim

/-- Take the least power of two at least `n`. Use the finite comparison through
exponent fifteen, then prime transfer, the prime odd part bound and the chief factor
recurrence. The cubic estimate also uses tests on simple divisors and radical quotients. -/
theorem pointwise_of_interval_orders {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (h : ∀ k, 16 ≤ k → k ≤ m → IntervalOrder k n → g n ≤ g (2 ^ k)) :
    g n ≤ g (2 ^ m) := by
  by_cases hf : n.primeFactorsList.length ≤ 5
  · exact g_le_g_two_pow_of_primeFactorsList_length_le_five hn hnm hf
  by_cases hd : 12 ∣ n ∨ 32 ∣ n ∨ 56 ∣ n ∨ 80 ∣ n
  · have hex : ∃ k : ℕ, n ≤ 2 ^ k := ⟨m, hnm⟩
    let k := Nat.find hex
    have hk : k ≤ m := Nat.find_min' hex hnm
    have hnk : n ≤ 2 ^ k := Nat.find_spec hex
    refine le_trans ?_ (g_pow_mono hk)
    by_cases h15 : k ≤ 15
    · exact pointwise_le_fifteen hn hnk h15
    by_cases ht : SmallCofactorTransfer n
    · exact (pointwise_of_small_cofactor_transfer hn (by omega : 16 ≤ k) ht).le
    by_cases hp : PrimeBinaryOrder n
    · obtain ⟨a, p, hprime, hp2, rfl, ha⟩ := hp
      let : Fact p.Prime := ⟨hprime⟩
      exact (PrimeBinary.interval hp2 (by omega : 16 ≤ k) ha hnk).le
    by_cases hodd : k ≤ 18 ∧ (oddPart n = 9 ∨ oddPart n = 15)
    · exact (NineFifteen.pointwise hodd.2 hnk hodd.1).le
    by_cases hpair : ∃ a u : ℕ, a ≤ 13 ∧ (u = 21 ∨ u = 27) ∧ n = 2 ^ a * u
    · obtain ⟨a, u, ha, hu, rfl⟩ := hpair
      rcases hu with rfl | rfl
      · exact (TwentyOne.interval ha (by omega : 16 ≤ k) hnk).le
      · exact (CubeInterval.interval ha (by omega : 16 ≤ k) hnk).le
    by_cases hsquare : k ≤ 18 ∧ ∃ a p : ℕ, p.Prime ∧ p ≠ 2 ∧ n = 2 ^ a * p ^ 2
    · obtain ⟨h18, a, p, hprime, hp2, rfl⟩ := hsquare
      let : Fact p.Prime := ⟨hprime⟩
      exact (SquareKernel.interval hp2 (by omega : 16 ≤ k) h18 hnk).le
    by_cases hproduct : ∃ a u : ℕ, a ≤ 12 ∧
        u ∈ SolvableInterval.primeProducts ∧ n = 2 ^ a * u
    · obtain ⟨a, u, ha, hu, rfl⟩ := hproduct
      exact (SolvableInterval.interval hu ha (by omega : 16 ≤ k) hnk).le
    by_cases hc : ChiefComparison k n
    · exact (pointwise_of_chief_comparison hn hc).le
    by_cases hs : 4 * n.factorization 2 + 12 ≤ 3 * k →
        (k < 27 → 4 * n.factorization 2 + 16 ≤ 3 * k) → ∃ s, s ∣ n ∧ PossibleSimpleOrder s
    · rcases hnk.lt_or_eq with hlt | he
      · have hlo : 2 ^ (k - 1) < n :=
          lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
        by_cases hq : 4 * n.factorization 2 + 12 ≤ 3 * k →
            (k < 27 → 4 * n.factorization 2 + 16 ≤ 3 * k) →
            ∃ d, d ∣ n ∧ 1024 < d ∧ 2 < d.primeFactors.card ∧ ∀ S, ¬ SingleSocleBound d S
        · exact h k (by omega) hk
            ⟨hlo, hlt, by omega, hd, ht, hp, fun h₁ h₂ => hodd ⟨h₁, h₂⟩,
              hpair, fun h₁ h₂ => hsquare ⟨h₁, h₂⟩, hproduct, hc, hs, hq⟩
        push Not at hq
        exact pointwise_of_single_socle_bounds hn hnk (by omega) hq.1 hq.2.1 hq.2.2
      · rw [he]
    push Not at hs
    exact pointwise_of_no_other_simple_order hn hnk (by omega) hs.1 hs.2.1 hs.2.2
  push Not at hd
  exact pointwise_of_not_dvd hnm hd.1 hd.2.1 hd.2.2.1 hd.2.2.2

/-- Up to exponent 18, seven orders suffice for odd parts below 64. -/
theorem pointwise_of_small_odd_part {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : m ≤ 18) (ho : oddPart n < 64) (hex : n ∉ smallOddPartOrders) :
    g n ≤ g (2 ^ m) :=
  pointwise_of_interval_orders hn hnm fun _ hk hkm h =>
    (hex (h.mem_smallOddPartOrders hk (hkm.trans hm) ho)).elim

/-! ## Exponents 16 through 32 -/

/-- The written proof enumerates the new orders below each power of two. -/
def PointwiseSixteenToEighteen : Prop :=
  ∀ m, 16 ≤ m → m ≤ 18 → ∀ n, IntervalOrder m n → g n ≤ g (2 ^ m)

/-- The written proof bounds the solvable and nonsolvable groups by a chief-factor recurrence
and treats the 147 orders that the recurrence leaves individually. -/
def PointwiseNineteenToThirtyTwo : Prop :=
  ∀ m, 19 ≤ m → m ≤ 32 → ∀ n, IntervalOrder m n → g n ≤ g (2 ^ m)

/-! ## Exponents 33 through 330 -/

/-- The three bounds at each remaining order below `2^m` for exponents `33` through `330`,
as fractions of `g(2^m)`. -/
structure MiddleBounds : Prop where
  /-- Solvable groups whose order has odd part at least `5` number at most `5/8` of `g(2^m)`. -/
  solvable : ∀ m, 33 ≤ m → m ≤ 330 → ∀ n, IntervalOrder m n → 5 ≤ oddPart n →
    8 * gWith (fun G => Group.IsSolvable G) n ≤ 5 * g (2 ^ m)
  /-- Nonsolvable groups whose order has odd part at least `5` number at most `2^-19` of
  `g(2^m)`. -/
  nonsolvable : ∀ m, 33 ≤ m → m ≤ 330 → ∀ n, IntervalOrder m n → 5 ≤ oddPart n →
    2 ^ 19 * gWith (fun G => ¬ Group.IsSolvable G) n ≤ g (2 ^ m)
  /-- Groups whose order has odd part `3` number at most `1/256` of `g(2^m)`. -/
  three : ∀ m, 33 ≤ m → m ≤ 330 → ∀ n, IntervalOrder m n → oddPart n = 3 →
    256 * g n ≤ g (2 ^ m)

/-- The three bounds give the pointwise comparison at exponents `33` through `330`. Powers of
two follow from monotonicity, and at odd part at least `5` the solvable and nonsolvable
fractions add to less than one. -/
theorem pointwise_of_middleBounds (h : MiddleBounds) {m : ℕ} (hm₃₃ : 33 ≤ m) (hm : m ≤ 330)
    {n : ℕ} (hn : IntervalOrder m n) : g n ≤ g (2 ^ m) := by
  have hnm := hn.upper
  by_cases h1 : oddPart n = 1
  · rw [eq_two_pow_of_oddPart_eq_one h1] at hnm ⊢
    exact g_pow_mono ((Nat.pow_le_pow_iff_right (by norm_num)).1 hnm.le)
  by_cases h3 : oddPart n = 3
  · have hthree := h.three m hm₃₃ hm n hn h3
    omega
  obtain ⟨k, hk⟩ := odd_oddPart (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hn.lower))
  have h5 : 5 ≤ oddPart n := by omega
  have hsol := h.solvable m hm₃₃ hm n hn h5
  have hnon := h.nonsolvable m hm₃₃ hm n hn h5
  rw [g_eq_solvable_add_nonsolvable n]
  omega

end Erdos1160

/-- info: 'Erdos1160.pointwise_of_interval_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_interval_orders

/-- info: 'Erdos1160.pointwise_of_middleBounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_middleBounds

/-- info: 'Erdos1160.pointwise_of_small_odd_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_small_odd_part

/-- info: 'Erdos1160.IntervalOrder.mem_smallOddPartOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.IntervalOrder.mem_smallOddPartOrders
