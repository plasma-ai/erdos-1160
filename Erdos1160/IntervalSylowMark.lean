module

public import Erdos1160.FifteenSylowDegreeCounts
public import Erdos1160.IntervalStagedBounds
public import Erdos1160.IntervalSuccessor

import all Erdos1160.FifteenSylowDegreeCounts
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.PrimeOrderGeneratorCensus

/-!
# Counting simple groups by a marked Sylow subgroup

Write `n = p^a m` with `p` odd and `p ∤ m`. A proper subgroup containing a
Sylow subgroup has order `p^a j` with `j ∣ m`. Its index `m / j` gives a
faithful coset action. Testing just the divisors of `m` suffices to bound
`j` and hence the number of additional generators needed.
-/

@[expose] public section

open Erdos1160.SeedThirteen

namespace Erdos1160

/-- The action has degree at most `d`. After marking a Sylow subgroup,
two additional elements of order `p` suffice to generate the group. -/
def SylowMarkTest (n p a d k b : ℕ) : Prop :=
  let m := n / p ^ a
  let t := d.factorial / p ^ (a + k)
  p.Prime ∧ 3 ≤ p ∧ n = p ^ a * m ∧ ¬ p ∣ m ∧ p ∣ n ∧
  d.factorial = p ^ a * p ^ k * t ∧ ¬ p ∣ t ∧
  2 ≤ a ∧ 1 < m ∧
  ((∀ i ∈ socleFactoredDivisors m, 1 < i → (i ≤ 32 → n ∣ i.factorial) →
    SylowIndexCondition p m i → i ≤ d) ∨ (a = 2 ∧ PrimeSquareDegreeTest n p m d)) ∧
  (∀ j ∈ socleFactoredDivisors m, j < m → (m / j ≤ 32 → n ∣ (m / j).factorial) →
    j < p * p) ∧
  2 * (p ^ k) ^ a * primeOrderPermutationCount d p ^ 2 ≤ b

instance (n p a d k b : ℕ) : Decidable (SylowMarkTest n p a d k b) := by
  unfold SylowMarkTest
  dsimp only
  infer_instance

theorem simple_le_of_sylow_mark {n p a d k b : ℕ} (h : SylowMarkTest n p a d k b) :
    gWith (fun G => IsSimpleGroup G) n ≤ b := by
  obtain ⟨hp, ho, hn, hm, hd, hf, ht, ha, hm₁, hdeg, hdiv, hle⟩ := h
  have hv : ∀ i ∈ socleFactoredDivisors n, p ^ a ∣ i → i < n →
      (n / i ≤ 32 → n ∣ (n / i).factorial) → i < p ^ a * p * p := by
    rintro i hi ⟨j, rfl⟩ hlt hfaith
    have hpos := pow_pos hp.pos a
    rw [socleFactoredDivisors_eq] at hi hdiv
    have hj : j ∣ n / p ^ a := Nat.dvd_of_mul_dvd_mul_left hpos
      ((Nat.mem_divisors.mp hi).1.trans hn.dvd)
    have hj' := Nat.lt_of_mul_lt_mul_left (hlt.trans_eq hn)
    rw [mul_assoc]
    refine Nat.mul_lt_mul_of_pos_left (hdiv j (Nat.mem_divisors.mpr ⟨hj, by omega⟩) hj' ?_) hpos
    rw [Nat.div_div_eq_div_mul]
    exact hfaith
  apply (simple_le_of_odd_sylow_mark (d := d) ?_ hp ho hn hm hd hf ht hv).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (card_prime_order_permutations_le d hp) 2)).trans hle
  intro G hi hG
  let : IsSimpleGroup G := hi
  rcases hdeg with hs | ⟨rfl, hs⟩
  · exact exists_embedding_of_sylow_index hp ha hm₁ hm hn hG hs
  · exact exists_embedding_of_prime_square_degree_test hp hG hn hm hm₁ hs

/-- The data needed to count a group once a Sylow subgroup is marked. -/
inductive SylowMethod where
  | power (degree excess : ℕ)
  | successor
  | partners (actionPrime degree first second smallDegree : ℕ)
  | staged

/-- The prime and exponent specify the marked subgroup. The rank bounds
the number of generators used for the automorphism count. -/
structure SylowMark where
  order : ℕ
  prime : ℕ
  exponent : ℕ
  method : SylowMethod
  cap : ℕ
  rank : ℕ

namespace SylowMark

def Count (x : SylowMark) : Prop :=
  match x.method with
  | .power d k => SylowMarkTest x.order x.prime x.exponent d k x.cap
  | .successor => SuccessorTest x.order x.prime ∧ x.cap = successorCap x.order x.prime
  | .partners s d q r e => SylowPartners.Check x.order s d x.prime x.exponent q r e x.cap
  | .staged => (x.order, x.cap) ∈ SylowPartners.stagedBounds

noncomputable instance (x : SylowMark) : Decidable x.Count := by
  unfold Count
  cases x.method <;> infer_instance

def Valid (x : SylowMark) : Prop :=
  x.Count ∧ x.prime.Prime ∧ x.prime ∣ x.order ∧ 0 < x.rank ∧
    x.order / x.prime ^ x.rank ≤ 32 ∧ ¬ x.order ∣ (x.order / x.prime ^ x.rank).factorial

noncomputable instance (x : SylowMark) : Decidable x.Valid := by
  unfold Valid
  infer_instance

/-- The index of a proper subgroup is too large for its order to reach
`p^r` if the factorial of `⌊n / p^r⌋` is not a multiple of `n`. -/
theorem aut_le {x : SylowMark} (h : x.Valid) (G : FiniteGrp.{0}) (hi : IsSimpleGroup G)
    (hg : Nat.card G = x.order) : Nat.card (MulAut G) ≤ x.order ^ x.rank := by
  let : IsSimpleGroup G := hi
  obtain ⟨_, hp, hd, h⟩ := h
  obtain ⟨T, hT, _, hgen⟩ := exists_generators_of_prime_order_test hp (hg.symm ▸ hd) hg h.1
    (by
      intro d _ _ _ hf
      by_contra! hle
      have hs : x.order / d ≤ x.order / x.prime ^ x.rank :=
        Nat.div_le_div_left hle (pow_pos hp.pos x.rank)
      exact h.2.2 ((hf (hs.trans h.2.1)).trans (Nat.factorial_dvd_factorial hs)))
  have ha := card_mulAut_le_card_pow_rank G
  rw [hg] at ha
  exact ha.trans (Nat.pow_le_pow_right (hg ▸ Nat.card_pos) ((Group.rank_le hgen).trans hT))

def successorPairs : List (ℕ × ℕ) := [
  (18960, 79), (25560, 71), (34440, 41), (35784, 71), (39732, 43), (51888, 47),
  (68880, 41), (74412, 53), (79464, 43), (82160, 79), (102660, 59), (103776, 47),
  (113460, 61), (148824, 53), (150348, 67), (178920, 71), (194472, 73), (205320, 59),
  (226920, 61), (246480, 79)]

/-- For the action on `p + 1` points, the full power of `p` in the factorial is `p`. -/
def successorRow (n p : ℕ) : SylowMark :=
  ⟨n, p, 1, .successor, successorCap n p, 3⟩

/-- Class and automorphism bounds for simple factors in the interval comparisons. -/
def rows : List SylowMark := [
  ⟨34848, 11, 2, .power 24 0, 2 ^ 142, 4⟩,
  ⟨36000, 5, 3, .power 24 1, 2 ^ 130, 5⟩,
  ⟨37632, 7, 2, .power 16 0, 2 ^ 75, 5⟩,
  ⟨42000, 5, 3, .power 28 3, 2 ^ 176, 5⟩,
  ⟨58320, 3, 6, .power 20 2, 2 ^ 103, 8⟩,
  ⟨65856, 7, 3, .power 24 0, 2 ^ 132, 5⟩,
  ⟨69696, 11, 2, .power 24 0, 2 ^ 142, 4⟩,
  ⟨74088, 7, 3, .power 27 0, 2 ^ 147, 5⟩,
  ⟨82320, 7, 3, .power 30 1, 2 ^ 192, 5⟩,
  ⟨104544, 11, 2, .power 24 0, 2 ^ 142, 4⟩,
  ⟨122472, 3, 7, .power 28 6, 2 ^ 201, 9⟩,
  ⟨127764, 13, 2, .power 28 0, 2 ^ 179, 4⟩,
  ⟨132496, 13, 2, .power 28 0, 2 ^ 179, 4⟩,
  ⟨139392, 11, 2, .power 24 0, 2 ^ 142, 4⟩,
  ⟨152460, 11, 2, .power 35 1, 2 ^ 246, 4⟩,
  ⟨174240, 11, 2, .power 24 0, 2 ^ 142, 4⟩,
  ⟨174960, 3, 7, .power 20 1, 2 ^ 96, 9⟩,
  ⟨180000, 5, 4, .power 24 0, 2 ^ 123, 6⟩,
  ⟨198744, 13, 2, .power 28 0, 2 ^ 179, 4⟩,
  ⟨202500, 5, 4, .power 27 2, 2 ^ 167, 6⟩,
  ⟨203280, 11, 2, .power 35 1, 2 ^ 246, 4⟩,
  ⟨209088, 11, 2, .power 24 0, 2 ^ 142, 4⟩,
  ⟨210000, 5, 4, .power 28 2, 2 ^ 174, 6⟩,
  ⟨244944, 3, 7, .power 28 6, 2 ^ 201, 9⟩,
  ⟨246840, 11, 2, .power 34 1, 2 ^ 238, 4⟩,
  ⟨247500, 5, 4, .power 36 4, 2 ^ 258, 6⟩,
  ⟨254100, 11, 2, .power 35 1, 2 ^ 246, 4⟩,
  ⟨44100, 7, 2, .partners 7 50 2 3 30, 2 ^ 150, 5⟩,
  ⟨47040, 7, 2, .partners 7 30 3 5 30, 2 ^ 170, 5⟩,
  ⟨62720, 7, 2, .partners 7 16 5 5 16, 2 ^ 71, 5⟩,
  ⟨98000, 5, 3, .partners 5 49 7 2 15, 2 ^ 227, 6⟩,
  ⟨98784, 7, 3, .partners 7 36 3 2 21, 2 ^ 112, 5⟩,
  ⟨101640, 11, 2, .partners 11 35 5 2 22, 2 ^ 113, 4⟩,
  ⟨102900, 7, 3, .partners 7 50 2 2 21, 2 ^ 158, 5⟩,
  ⟨105336, 19, 1, .partners 19 77 2 2 36, 2 ^ 212, 3⟩,
  ⟨109760, 7, 3, .partners 7 40 5 2 21, 2 ^ 144, 5⟩,
  ⟨123480, 7, 3, .partners 7 45 3 2 24, 2 ^ 153, 5⟩,
  ⟨131712, 7, 3, .partners 7 48 3 2 21, 2 ^ 164, 5⟩,
  ⟨148176, 7, 3, .partners 7 54 3 2 21, 2 ^ 203, 5⟩,
  ⟨153600, 2, 11, .partners 2 25 5 2 15, 2 ^ 253, 14⟩,
  ⟨164640, 7, 3, .partners 7 60 3 2 32, 2 ^ 235, 5⟩,
  ⟨166600, 17, 1, .partners 7 50 2 17 50, 2 ^ 281, 4⟩,
  ⟨226380, 7, 3, .partners 7 44 2 2 30, 2 ^ 128, 5⟩,
  ⟨35280, 7, 2, .staged, 2 ^ 58, 5⟩,
  ⟨42336, 7, 2, .staged, 2 ^ 187, 5⟩,
  ⟨54000, 5, 3, .staged, 2 ^ 187, 6⟩,
  ⟨70560, 7, 2, .staged, 2 ^ 120, 5⟩,
  ⟨97020, 7, 2, .staged, 2 ^ 219, 5⟩,
  ⟨132300, 7, 2, .staged, 2 ^ 265, 5⟩,
  ⟨255528, 13, 2, .staged, 2 ^ 270, 4⟩] ++
    successorPairs.map (fun x => successorRow x.1 x.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem valid : ∀ x ∈ rows, x.Valid := by decide +kernel

def atOrder (s : ℕ) : Option SylowMark :=
  rows.find? fun x => x.order == s

theorem bounds {s : ℕ} {x : SylowMark} (hx : atOrder s = some x) :
    (∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = s →
      Nat.card (MulAut G) ≤ s ^ x.rank) ∧
    gWith (fun G => IsSimpleGroup G) s ≤ x.cap := by
  have h := valid x (List.mem_of_find?_eq_some hx)
  have he : x.order = s :=
    eq_of_beq (List.find?_some (p := fun y : SylowMark => y.order == s) hx)
  subst s
  refine ⟨aut_le h, ?_⟩
  have ht := h.1
  unfold Count at ht
  cases hm : x.method <;> rw [hm] at ht
  · exact simple_le_of_sylow_mark ht
  · exact (simple_le_successor ht.1).trans_eq ht.2.symm
  · exact SylowPartners.simple_le ht
  · exact SylowPartners.staged_le ht

end SylowMark

end Erdos1160

/-- info: 'Erdos1160.simple_le_of_sylow_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_le_of_sylow_mark

/-- info: 'Erdos1160.SylowMark.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowMark.valid
