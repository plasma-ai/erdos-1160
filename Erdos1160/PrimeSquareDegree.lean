module

public import Erdos1160.CrossSylowNormalizerAction
public import Erdos1160.SharedPrimeSquareIntersection
public import Erdos1160.SylowIndexCondition

/-!
# Permutation degrees from incidences of Sylow subgroups of order `p²`

When the Sylow count `r` is not one modulo `p²`, two Sylow subgroups share
a subgroup of order `p`. Consider the conjugates of this intersection.
If each conjugate lies in `b` Sylow subgroups and each Sylow subgroup
contains `k` conjugates, double counting gives `i b = r k`, where `i` is
the index of the normalizer of the intersection. This determines `k`
without a separate search.
-/

@[expose] public section

open Subgroup Equiv Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160

/-- For Sylow count `r` above the degree limit `d`, require a shared line
and test a relation on its orbit size, Sylow multiplicity and the number
of lines in this orbit inside each Sylow subgroup. -/
def LineTestAt (n p m d r : ℕ) (test : ℕ → ℕ → ℕ → Prop) : Prop :=
  1 < r → r ≡ 1 [MOD p] → (r ≤ 32 → n ∣ r.factorial) →
    ¬ (m / r).Coprime ((p ^ 2 - 1) * (p ^ 2 - p)) → d < r →
    ¬ p ^ 2 ∣ r - 1 ∧
      ∀ i ∈ socleFactoredDivisors m, 1 < i → (i ≤ 32 → n ∣ i.factorial) →
        ∀ b ∈ socleFactoredDivisors (m / i), 1 < b → b ≡ 1 [MOD p] →
          let k := i * b / r
          i * b = r * k → i % p ≤ k → k * (b * (k - 1) + 1 - k) ≤ i → test i b k

instance (n p m d r : ℕ) (test : ℕ → ℕ → ℕ → Prop) [∀ i b k, Decidable (test i b k)] :
    Decidable (LineTestAt n p m d r test) := by
  unfold LineTestAt
  infer_instance

/-- The degree test restricted to one possible Sylow count. -/
def SquareDegreeAt (n p m d r : ℕ) : Prop :=
  LineTestAt n p m d r fun i _ _ => i ≤ d

instance (n p m d r : ℕ) : Decidable (SquareDegreeAt n p m d r) := by
  unfold SquareDegreeAt
  infer_instance

/-- Numerical conditions for an action of degree at most `d` when the Sylow
subgroups have order `p²`. -/
def PrimeSquareDegreeTest (n p m d : ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors m, SquareDegreeAt n p m d r

instance (n p m d : ℕ) : Decidable (PrimeSquareDegreeTest n p m d) := by
  unfold PrimeSquareDegreeTest
  infer_instance

theorem shared_pair_of_no_embedding {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] {n p m d : ℕ} {test : ℕ → ℕ → ℕ → Prop}
    (hp : p.Prime) (hG : Nat.card G = n) (hn : n = p ^ 2 * m)
    (hm : ¬ p ∣ m) (hm₁ : 1 < m)
    (hact : ¬ ∃ f : G →* Perm (Fin d), Function.Injective f)
    (h : LineTestAt n p m d (Nat.card (Sylow p G)) test) :
    ∃ P Q : Sylow p G, P ≠ Q ∧
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = p ∧
      let H := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
      let b := Nat.card (Sylow p H)
      d < H.index ∧ ∃ k, H.index * b = Nat.card (Sylow p G) * k ∧ test H.index b k := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ Nat.card G := hG ▸ hn ▸
    dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) m
  have hns : ¬ Group.IsSolvable G := by
    intro hsol
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsol⟩⟩
    have he := (Nat.prime_dvd_prime_iff_eq hp IsSimpleGroup.prime_card).mp hdiv
    have hlt : p < Nat.card G := by
      rw [hG, hn, pow_two, mul_assoc]
      exact lt_mul_of_one_lt_right hp.pos (one_lt_mul_of_lt_of_le hp.one_lt hm₁.le)
    exact hlt.ne he
  have hP (P : Sylow p G) := sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm
  let U : Sylow p G := default
  obtain ⟨_, hpos, hmod, hf⟩ := cross_sylow_count U hdiv hns (hP U).2
  rcases le_or_gt (Nat.card (Sylow p G)) d with hd | hd
  · rw [U.card_eq_index_normalizer] at hd hpos
    have ht : normalizer (U : Set G) ≠ ⊤ := fun he => by rw [he, index_top] at hpos; omega
    exact (hact (exists_embedding_perm_of_le hd
      (exists_embedding_of_simple_subgroup_index _ ht rfl))).elim
  obtain ⟨hnd, htab⟩ := h hpos hmod (fun _ => hG ▸ hf)
    (actual_prime_square_normalizer_not_coprime U (hP U).1 (hP U).2 hns) hd
  have hdv : ∀ e ∈ (p ^ 2).divisors, e < p ^ 2 → e ≠ p → p ^ 2 ∣ p ^ 2 / e := by
    intro e he hlt hne
    obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors he)
    have hb' := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    have hb₁ : b ≠ 1 := by rintro rfl; simp at hne
    rw [show b = 0 by omega, pow_zero, Nat.div_one]
  obtain ⟨P, Q, hne, hR⟩ := exists_shared_sylow_subgroup_of_count (fun P => (hP P).1)
    (pow_pos hp.pos _) hnd hdv
  let H := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
  obtain ⟨ht, hi, hfact, b, hb, hcard, hb₁, hbmod, k, _, hlo, hbound, hflag⟩ :=
    shared_line_multiplicity_of_pair hG hn hm hm₁ P Q hne hR
  have he : H.index * b / Nat.card (Sylow p G) = k := by
    rw [hflag, Nat.mul_div_cancel_left _ (by omega)]
  have hi' := htab H.index (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hi, by omega⟩)
    (one_lt_index_of_ne_top ht) (fun _ => hfact) b (socleFactoredDivisors_eq _ ▸ hb) hb₁ hbmod
  dsimp only at hi'
  rw [he] at hi'
  have hgt : d < H.index := by
    by_contra! hle
    exact hact (exists_embedding_perm_of_le hle
      (exists_embedding_of_simple_subgroup_index H ht rfl))
  subst b
  exact ⟨P, Q, hne, hR, hgt, k, hflag, hi' hflag hlo hbound⟩

theorem exists_embedding_of_prime_square_count {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] {n p m d : ℕ} (hp : p.Prime) (hG : Nat.card G = n) (hn : n = p ^ 2 * m)
    (hm : ¬ p ∣ m) (hm₁ : 1 < m)
    (h : SquareDegreeAt n p m d (Nat.card (Sylow p G))) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  by_contra hact
  obtain ⟨_, _, _, _, hgt, _, _, hle⟩ :=
    shared_pair_of_no_embedding (test := fun i _ _ => i ≤ d) hp hG hn hm hm₁ hact h
  exact hgt.not_ge hle

theorem exists_embedding_of_prime_square_degree_test {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] {n p m d : ℕ} (hp : p.Prime) (hG : Nat.card G = n) (hn : n = p ^ 2 * m)
    (hm : ¬ p ∣ m) (hm₁ : 1 < m) (h : PrimeSquareDegreeTest n p m d) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  apply exists_embedding_of_prime_square_count hp hG hn hm hm₁
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm).2
  exact h _ (socleFactoredDivisors_eq _ ▸
    Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, by omega⟩)

/-- A degree bound of one excludes a simple group of the given order. -/
theorem simple_zero_of_prime_square_degree_test {n p m : ℕ} (hp : p.Prime)
    (hn : n = p ^ 2 * m) (hm : ¬ p ∣ m) (hm₁ : 1 < m) (h : PrimeSquareDegreeTest n p m 1) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  obtain ⟨f, hf⟩ := exists_embedding_of_prime_square_degree_test hp hG hn hm hm₁ h
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_perm, Nat.card_fin, Nat.factorial_one] at hle
  exact (Finite.one_lt_card (α := G)).not_ge hle

end Erdos1160
