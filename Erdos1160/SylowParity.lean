module

public import Erdos1160.SmallDegreeExclusions
import all Erdos1160.Order1980Simple
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SimpleCharacterTest
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# An odd number of Sylow subgroups of prime order

The normalizer contains a Sylow two-subgroup. If the centralizer
has odd order, this two-subgroup embeds in the automorphism group
of a cyclic group of prime order. It is therefore cyclic, contrary
to transfer.
-/

@[expose] public section

open Subgroup Erdos1160.SeedThirteen Erdos1160.SeedFifteen

namespace Erdos1160.CharacterRows

theorem even_centralizer_of_odd_count {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (Q : Sylow p G) (hp : p ≠ 2) (hQ : Nat.card Q = p)
    (h₂ : 2 ∣ Nat.card G) (hr : ¬ 2 ∣ Nat.card (Sylow p G)) :
    2 ∣ Nat.card (centralizer (Q : Set G)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := normalizer (Q : Set G)
  let R : Sylow 2 N := default
  have hi : ¬ 2 ∣ (R.toSubgroup.map N.subtype).index := by
    rw [index_map_subtype]
    rw [Q.card_eq_index_normalizer] at hr
    exact fun h => (Nat.prime_two.dvd_mul.mp h).elim R.not_dvd_index hr
  let P := (R.isPGroup'.map N.subtype).toSylow hi
  have hPN : P.toSubgroup ≤ N := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  let f := Q.toSubgroup.normalizerMonoidHom.comp (inclusion hPN)
  by_contra hc
  have hinj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply eq_bot_iff.mpr
    intro z hz
    by_contra h
    have hne : z ≠ 1 := fun he => h (he ▸ one_mem _)
    have hmem : inclusion hPN z ∈ Q.toSubgroup.normalizerMonoidHom.ker := hz
    rw [Q.toSubgroup.normalizerMonoidHom_ker] at hmem
    have hd := (centralizer (Q : Set G)).orderOf_dvd_natCard (show z.val ∈ _ from hmem)
    rw [Subgroup.orderOf_coe] at hd
    exact hc ((P.isPGroup'.dvd_orderOf hne).trans hd)
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  have hu : IsCyclic (ZMod (Nat.card Q))ˣ := by
    rw [hQ]
    exact ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  let : IsCyclic (MulAut Q) := (IsCyclic.mulAutMulEquiv Q).isCyclic.mpr hu
  have hcyc : IsCyclic P := isCyclic_of_injective f hinj
  have hcard := Nat.le_of_dvd (Nat.card_pos (α := P)) (P.dvd_card_of_dvd_card h₂)
  have hindex : 1 < P.index := by
    have hprime := (Fact.out : p.Prime)
    have hd : p ∣ Nat.card G := hQ ▸ Q.toSubgroup.card_subgroup_dvd_card
    rw [← P.toSubgroup.card_mul_index, P.card_eq_multiplicity] at hd
    have hdiv := (hprime.dvd_mul.mp hd).resolve_left fun h =>
      hp ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h))
    exact hprime.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero P.index_ne_zero_of_finite) hdiv)
  exact noncentral_sylow_normalizer_of_simple P hcard hindex
    (hcyc.normalizer_le_centralizer ((Nat.minFac_eq_two_iff _).mpr h₂))

/-- A possible normalizer quotient, with the same involution class for all degrees. -/
def Compatible (n p r t : ℕ) : Prop :=
  characterChoice n p r t 1 0 ∧
    (2 ∣ n / r / (p * t) → ∃ u ∈ socleFactoredDivisors n, ∀ d ∈ degreeTable n,
      ¬ InvolutionValue n p u d → characterChoice n p r t 1 d)

instance (n p r t : ℕ) : Decidable (Compatible n p r t) := by
  unfold Compatible
  infer_instance

theorem compatible_choice {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {n p a : ℕ} [Fact p.Prime] (hn : 2 < n) (h₂ : 2 ∣ n)
    (he : n = p * a) (ha : ¬ p ∣ a) (hG : Nat.card G = n)
    (hns : ¬ Group.IsSolvable G) (Q : Sylow p G) :
    let r := Nat.card (Sylow p G)
    Nat.card Q = p ∧ Nat.card (normalizer (Q : Set G)) = n / r ∧
    r ∈ socleFactoredDivisors a ∧ primeSylowIncidenceConditions 10 n p r ∧
      ∃ t ∈ socleFactoredDivisors (p - 1), Compatible n p r t ∧
        Nat.card (centralizer (Q : Set G)) = p * (n / r / (p * t)) := by
  obtain ⟨hQ, hr, _, t, hb, hc, hC⟩ :=
    actual_choice_at_count hn h₂ he ha hG hns Q (few_one G)
  obtain ⟨_, hN, _, hi⟩ := actual_incidence_conditions 10 hn hG he ha hns Q
  refine ⟨hQ, hN, hr, hi, t, hb, ⟨realized_choice hc, ?_⟩, hC⟩
  intro h
  obtain ⟨u, hu, hrow⟩ := hc
  rw [← socleFactoredDivisors_eq] at hu
  exact ⟨u, hu, fun d _ hd => hrow d (Or.inr ⟨h, hd⟩)⟩

def ParityTest (n p a : ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 10 n p r →
    ∀ t ∈ socleFactoredDivisors (p - 1), Compatible n p r t →
      ¬ 2 ∣ r ∧ ¬ 2 ∣ p * (n / r / (p * t))

instance (n p a : ℕ) : Decidable (ParityTest n p a) := by
  unfold ParityTest
  infer_instance

theorem zero_of_parity {n p a : ℕ} (hn : 2 < n) (h₂ : 2 ∣ n) (hp : p.Prime) (hp₂ : p ≠ 2)
    (he : n = p * a) (ha : ¬ p ∣ a) (ht : ParityTest n p a) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  apply simple_count_zero_of_false hn h₂
  intro G _ _ _ hG hns
  let : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p G := default
  obtain ⟨hQ, _, hr, hi, t, hb, hchoice, hC⟩ := compatible_choice hn h₂ he ha hG hns Q
  obtain ⟨ho, hc⟩ := ht _ hr hi t hb hchoice
  exact hc (hC ▸ even_centralizer_of_odd_count Q hp₂ hQ (hG ▸ h₂) ho)

end Erdos1160.CharacterRows

/-- info: 'Erdos1160.CharacterRows.zero_of_parity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CharacterRows.zero_of_parity
