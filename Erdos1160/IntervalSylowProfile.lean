module

public import Erdos1160.IntervalMutualNormalizers
public import Erdos1160.IntervalSimpleDivisors
public import Erdos1160.PrimeSquareDegree

import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Simultaneous Sylow counts

Keep the same count for each prime in the character, normalizer and
intersection tests. A count that forces a faithful action on one point
cannot occur in a nontrivial simple group.
-/

@[expose] public section

namespace Erdos1160.ForcedNormalizer

open SeedThirteen SeedFifteen

def Full (n p a : ℕ) : Prop :=
  p.Prime ∧ 0 < a ∧ p ^ a ∣ n ∧ ¬ p ∣ n / p ^ a

instance (n p a : ℕ) : Decidable (Full n p a) := by
  unfold Full
  infer_instance

def Count (n p a r : ℕ) : Prop :=
  r ∈ socleFactoredDivisors (n / p ^ a) ∧ 1 < r ∧ r ≡ 1 [MOD p] ∧
    (r ≤ 32 → n ∣ r.factorial)

instance (n p a r : ℕ) : Decidable (Count n p a r) := by
  unfold Count
  infer_instance

def Link (n p a r q b s : ℕ) : Prop :=
  ¬ p ∣ s → Mutual n p a r q b s

instance (n p a r q b s : ℕ) : Decidable (Link n p a r q b s) := by
  unfold Link
  infer_instance

structure Profile (n : ℕ) (f : ℕ → ℕ) : Prop where
  count : ∀ p a, Full n p a → Count n p a (f p)
  once : ∀ p, PrimeDividesOnce n p → primeSylowIncidenceConditions 10 n p (f p) ∧
    characterAtCount n p (f p) ∧ momentAtCount n p (f p)
  square : ∀ p, Full n p 2 → 1 < n / p ^ 2 → ¬ SquareDegreeAt n p (n / p ^ 2) 1 (f p)
  link : ∀ p a q b, Full n p a → Full n q b →
    (∀ t ∈ (q ^ b).divisors, q ^ b ≡ t [MOD p] → t = q ^ b) → Link n p a (f p) q b (f q)

theorem profile {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {n : ℕ}
    (hgt : 2 < n) (h₂ : 2 ∣ n) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
    Profile n (fun p => Nat.card (Sylow p G)) := by
  have card (p a : ℕ) [Fact p.Prime] (h : Full n p a) (P : Sylow p G) :
      Nat.card P = p ^ a ∧ P.index = n / p ^ a :=
    sylow_card_index_of_card_eq_prime_pow_mul P
      (hG.trans (Nat.mul_div_cancel' h.2.2.1).symm) h.2.2.2
  constructor
  · intro p a h
    let : Fact p.Prime := ⟨h.1⟩
    let P : Sylow p G := default
    have hd : p ∣ Nat.card G := hG ▸ (dvd_pow_self p h.2.1.ne').trans h.2.2.1
    obtain ⟨hr, hpos, hmod, hfact⟩ := cross_sylow_count P hd hns (card p a h P).2
    rw [Count, socleFactoredDivisors_eq]
    exact ⟨hr, hpos, hmod, fun _ => hG ▸ hfact⟩
  · rintro p ⟨hp, hd, ha⟩
    let : Fact p.Prime := ⟨hp⟩
    have he := (Nat.mul_div_cancel' hd).symm
    have h := actual_incidence_conditions 10 hgt hG he ha hns (default : Sylow p G)
    exact ⟨h.2.2.2, characterAtCount_of_simple hgt h₂ he ha hG hns,
      momentAtCount_of_simple hgt h₂ he ha hG hns⟩
  · intro p hp hm h
    obtain ⟨f, hf⟩ := exists_embedding_of_prime_square_count hp.1 hG
      (Nat.mul_div_cancel' hp.2.2.1).symm hp.2.2.2 hm h
    have hle := Nat.card_le_card_of_injective f hf
    rw [hG, Nat.card_perm, Nat.card_fin, Nat.factorial_one] at hle
    omega
  · intro p a q b hp hq ht hd
    let : Fact p.Prime := ⟨hp.1⟩
    let : Fact q.Prime := ⟨hq.1⟩
    exact mutual_of_fixed hG (fun P => (card p a hp P).1) default (card q b hq default).1 hd ht

theorem zero_of_profile {n : ℕ} (hgt : 2 < n) (h₂ : 2 ∣ n) (hx : ∀ f, ¬ Profile n f) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  apply hx _ (profile hgt h₂ hG ?_)
  intro hv
  let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
  have hv := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h₂)
  rw [hG] at hv
  omega

end Erdos1160.ForcedNormalizer

/-- info: 'Erdos1160.ForcedNormalizer.zero_of_profile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ForcedNormalizer.zero_of_profile
