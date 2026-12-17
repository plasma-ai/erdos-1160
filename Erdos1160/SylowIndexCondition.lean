module

public import Erdos1160.IndexPrimeTwoGeneratorCount
public import Erdos1160.SeedThirteenPrimeSocleDivisors
public import Erdos1160.SharedSylowPrimeIndex
public import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.TwiceOddOrderCount

/-!
# Permutation degrees from intersections of Sylow subgroups

Suppose `p^a` is the full `p`-part of a simple group of order `p^a m`, with
`a ≥ 2`. Either the number of Sylow subgroups is one modulo `p²`, or two of
them meet in a subgroup of index `p`. In the second case its normalizer
contains both Sylow subgroups. The index of the normalizer and the number
of Sylow subgroups it contains have product dividing `m`. When the normalizer
has order twice an odd number, both Sylow subgroups at an odd prime lie
in its subgroup of index two.
-/

@[expose] public section

open Finset Equiv Subgroup Erdos1160.SeedThirteen

namespace Erdos1160

/-- An index compatible with the action on Sylow subgroups or on conjugates
of a shared subgroup of index `p`. -/
def SylowIndexCondition (p m i : ℕ) : Prop :=
  p ^ 2 ∣ i - 1 ∨
    let c := m / i
    let t := if p ≠ 2 ∧ c % 4 = 2 then c / 2 else c
    ∃ b ∈ socleFactoredDivisors t, 1 < b ∧ b ≡ 1 [MOD p]

instance (p m i : ℕ) : Decidable (SylowIndexCondition p m i) := by
  unfold SylowIndexCondition
  dsimp only
  infer_instance

private theorem sylow_count_dvd_of_index_two {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {P Q : Sylow p G} (hne : P ≠ Q) (hp : p ≠ 2)
    (hi : P.index % 4 = 2) :
    ∃ b ∈ socleFactoredDivisors (P.index / 2), 1 < b ∧ b ≡ 1 [MOD p] := by
  have hodd (R : Sylow p G) : Odd (Nat.card R) := by
    obtain ⟨k, hk⟩ := R.isPGroup'.exists_card_eq
    rw [hk]
    exact (Nat.Prime.odd_of_ne_two Fact.out hp).pow
  have hk : Odd (P.index / 2) := by rw [Nat.odd_iff]; omega
  have hc : Nat.card G = 2 * (Nat.card P * (P.index / 2)) := by
    rw [mul_left_comm, show 2 * (P.index / 2) = P.index by omega]
    exact P.card_mul_index.symm
  obtain ⟨T, hT, _⟩ := twice_odd_split ((hodd P).mul hk).not_two_dvd_nat hc
  have ht : T.index = 2 := by
    rw [index_eq_card_div, hc, hT, Nat.mul_div_cancel _ (hT ▸ Nat.card_pos)]
  let : T.Normal := normal_of_index_eq_two ht
  have hle (R : Sylow p G) : R.toSubgroup ≤ T := by
    apply relIndex_eq_one.mp
    exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr (hodd R))
      (T.relIndex_dvd_card R) (ht ▸ T.relIndex_dvd_index_of_normal R)
  let P' := P.subtype (hle P)
  let Q' := Q.subtype (hle Q)
  let : Nontrivial (Sylow p T) := ⟨⟨P', Q', fun h => hne (Sylow.subtype_injective h)⟩⟩
  have he : P'.index * 2 = P.index := ht ▸ relIndex_mul_index (hle P)
  have hidx : P'.index = P.index / 2 := by omega
  refine ⟨Nat.card (Sylow p T), ?_, Finite.one_lt_card, card_sylow_modEq_one p T⟩
  rw [socleFactoredDivisors_eq, ← hidx]
  exact Nat.mem_divisors.mpr ⟨P'.card_dvd_index, P'.toSubgroup.index_ne_zero_of_finite⟩

private theorem sylow_index_of_two_subgroups {G : Type*} [Group G] [Finite G]
    {p m : ℕ} [Fact p.Prime] {P Q : Sylow p G} (hne : P ≠ Q) (hi : P.index = m)
    (H : Subgroup G) (hP : P.toSubgroup ≤ H) (hQ : Q.toSubgroup ≤ H) :
    H.index ∣ m ∧ SylowIndexCondition p m H.index := by
  let P' := P.subtype hP
  let Q' := Q.subtype hQ
  let : Nontrivial (Sylow p H) := ⟨⟨P', Q', fun h => hne (Sylow.subtype_injective h)⟩⟩
  have he : P'.index * H.index = m := (relIndex_mul_index hP).trans hi
  refine ⟨he ▸ dvd_mul_left _ _, Or.inr ?_⟩
  dsimp only
  rw [← he, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  split
  · next h =>
      exact sylow_count_dvd_of_index_two (P := P') (Q := Q')
        (fun heq => hne (Sylow.subtype_injective heq)) h.1 h.2
  · exact ⟨Nat.card (Sylow p H), socleFactoredDivisors_eq _ ▸
      Nat.mem_divisors.mpr ⟨P'.card_dvd_index, P'.toSubgroup.index_ne_zero_of_finite⟩,
      Finite.one_lt_card, card_sylow_modEq_one p H⟩

/-- A simple group with a nontrivial square dividing its order has a proper
subgroup with one of two arithmetic restrictions on the index. -/
theorem exists_subgroup_of_sylow_index {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p a m : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hm : 1 < m) (hpm : ¬ p ∣ m)
    (hG : Nat.card G = p ^ a * m) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ∣ m ∧ SylowIndexCondition p m H.index := by
  let : Fact p.Prime := ⟨hp⟩
  have hP (P : Sylow p G) : Nat.card P = p ^ a ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P hG hpm
  have hproper (R : Subgroup G) (hr : 1 < Nat.card R) (hlt : Nat.card R < Nat.card G) :
      normalizer (R : Set G) ≠ ⊤ := by
    intro ht
    let : R.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h
    · rw [h, card_bot] at hr
      omega
    · rw [h, card_top] at hlt
      exact lt_irrefl _ hlt
  have hpos := pow_pos hp.pos a
  have hlt : p ^ a < Nat.card G := by
    rw [hG]
    exact lt_mul_of_one_lt_right hpos hm
  by_cases hs : p ^ 2 ∣ Nat.card (Sylow p G) - 1
  · let P : Sylow p G := default
    refine ⟨normalizer (P : Set G), hproper _ ?_ ?_, ?_⟩
    · rw [(hP P).1]
      exact one_lt_pow₀ hp.one_lt (by omega)
    · rw [(hP P).1]
      exact hlt
    · rw [← P.card_eq_index_normalizer, ← (hP P).2]
      exact ⟨P.card_dvd_index, Or.inl hs⟩
  have hdv : ∀ d ∈ (p ^ a).divisors, d < p ^ a → d ≠ p ^ (a - 1) → p ^ 2 ∣ p ^ a / d := by
    intro d hd hdlt hne
    obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd)
    have hba : b < a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hdlt
    have hne' : b ≠ a - 1 := fun h => hne (by rw [h])
    rw [← Nat.pow_sub_mul_pow p hb, Nat.mul_div_cancel _ (pow_pos hp.pos b)]
    exact pow_dvd_pow p (by omega)
  obtain ⟨P, Q, hne, hR⟩ := exists_shared_sylow_subgroup_of_count
    (fun P => (hP P).1) hpos hs hdv
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hle (T : Sylow p G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let U := R.subgroupOf T.toSubgroup
    have hU : Nat.card U = p ^ (a - 1) :=
      (Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have hidx : U.index = (Nat.card T).minFac := by
      rw [index_eq_card_div, hU, (hP T).1, hp.pow_minFac (by omega)]
      nth_rw 1 [show a = a - 1 + 1 by omega]
      rw [pow_succ', Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    exact (normal_subgroupOf_iff_le_normalizer hRT).mp (normal_of_index_eq_minFac_card hidx)
  refine ⟨H, hproper R ?_ ?_, sylow_index_of_two_subgroups hne (hP P).2 H
    (hle P inf_le_left) (hle Q inf_le_right)⟩
  · change 1 < Nat.card ↥(P.toSubgroup ⊓ Q.toSubgroup)
    rw [hR]
    exact one_lt_pow₀ hp.one_lt (by omega)
  · exact (card_le_of_le (show R ≤ P.toSubgroup from inf_le_left)).trans_lt
      ((hP P).1.trans_lt hlt)

/-- Any upper bound for the surviving indices yields a faithful permutation
action of at most that degree. -/
theorem exists_embedding_of_sylow_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p a m d : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hm : 1 < m) (hpm : ¬ p ∣ m)
    (hn : n = p ^ a * m) (hG : Nat.card G = n)
    (h : ∀ i ∈ socleFactoredDivisors m, 1 < i → (i ≤ 32 → n ∣ i.factorial) →
      SylowIndexCondition p m i → i ≤ d) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  obtain ⟨H, ht, hd, hi⟩ := exists_subgroup_of_sylow_index hp ha hm hpm (hG.trans hn)
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => ht (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hc, index_bot, hG] at hf
  have hle := h H.index (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by omega⟩)
    (one_lt_index_of_ne_top ht) (fun _ => hf) hi
  exact exists_embedding_perm_of_le hle (exists_embedding_of_simple_subgroup_index H ht rfl)

/-- Test the indices of subgroups containing a Sylow subgroup at a specified prime. -/
def SylowDegreeTest (n p d : ℕ) : Prop :=
  let a := n.factorization p
  let m := ordCompl[p] n
  2 ≤ a ∧ 1 < m ∧ ∀ i ∈ socleFactoredDivisors m, 1 < i → (i ≤ 32 → n ∣ i.factorial) →
    SylowIndexCondition p m i → i ≤ d

instance (n p d : ℕ) : Decidable (SylowDegreeTest n p d) := by
  unfold SylowDegreeTest
  dsimp only
  infer_instance

theorem exists_embedding_of_sylow_degree_test {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p d : ℕ} (hp : p.Prime) (hG : Nat.card G = n) (h : SylowDegreeTest n p d) :
    ∃ f : G →* Perm (Fin d), Function.Injective f :=
  exists_embedding_of_sylow_index hp h.1 h.2.1
    (Nat.not_dvd_ordCompl hp (hG ▸ Nat.card_pos.ne'))
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm hG h.2.2

/-- A bound of one for the permutation degree rules out every simple group. -/
theorem simple_zero_of_sylow_degree_test {n : ℕ}
    (h : ∃ p ∈ n.primeFactors, SylowDegreeTest n p 1) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  obtain ⟨p, hp, ht⟩ := h
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  obtain ⟨f, hf⟩ := exists_embedding_of_sylow_degree_test (Nat.prime_of_mem_primeFactors hp) hG ht
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_perm, Nat.card_fin, Nat.factorial_one] at hle
  exact (Finite.one_lt_card (α := G)).not_ge hle

end Erdos1160

/-- info: 'Erdos1160.simple_zero_of_sylow_degree_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_zero_of_sylow_degree_test
