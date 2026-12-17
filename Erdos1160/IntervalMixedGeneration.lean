module

public import Erdos1160.IntervalMixedModels

import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.SylowIndexCondition

/-!
# A Sylow subgroup and one or two additional generators

Choose the first element outside the normalizer. If the resulting subgroup
is proper, it gives a coset action. The number of Sylow subgroups in it
is a nontrivial divisor of the index over the marked subgroup.
If two elements still do not generate, bound the degree of the resulting
coset action so that the count can continue with a smaller degree.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.SylowPartners

open SeedThirteen

def Step (n p m q r d e f : ℕ) : Prop :=
  ∀ j ∈ socleFactoredDivisors m, j < m → q ∣ j →
    (m / j ≤ 32 → n ∣ (m / j).factorial) →
    ∀ b ∈ socleFactoredDivisors (if p ≠ 2 ∧ j % 4 = 2 then j / 2 else j),
      1 < b → b ≡ 1 [MOD p] →
      (d ≤ e ∨ m / j ≤ e) ∧
        (m / j / r ≤ f ∨ m / j / r ≤ 32 ∧ ¬ n ∣ (m / j / r).factorial)

instance (n p m q r d e f : ℕ) : Decidable (Step n p m q r d e f) := by
  unfold Step
  infer_instance

private theorem index_factorial {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (K : Subgroup G) (hK : K ≠ ⊤) : Nat.card G ∣ K.index.factorial := by
  obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index K hK rfl
  simpa only [Nat.card_perm, Nat.card_fin] using Subgroup.card_dvd_of_injective f hf

/-- Mark a Sylow subgroup. Either the two elements complete a generating set or
the resulting proper subgroup supplies a faithful action on at most `f` points. -/
theorem models_or_small {n p a m q r d e f : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hq : q.Prime) (hqp : q ≠ p) (hqn : q ∣ n)
    (hr : r.Prime) (hrn : r ∣ n) (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (hm₁ : 1 < m)
    (ht : Step n p m q r d e f)
    (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = n)
    (hf : ∃ f : G →* Perm (Fin d), Function.Injective f) :
    Model p a q 1 d G ∨ Model p a q r e G ∨
      (∃ g : G →* Perm (Fin f), Function.Injective g) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  let P : Sylow p G := default
  have hp₀ := pow_pos hp.pos a
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm).1
  have hN : normalizer (P : Set G) ≠ ⊤ := by
    intro h
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp h
    rcases Subgroup.Normal.eq_bot_or_eq_top P.toSubgroup with hb | hb
    · rw [hb, card_bot] at hP
      exact (one_lt_pow₀ hp.one_lt ha.ne').ne hP
    · rw [hb, card_top, hG, hn] at hP
      exact (lt_mul_of_one_lt_right hp₀ hm₁).ne hP.symm
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ hqn)
  obtain ⟨x, hx, hout⟩ := prime_order_outside hq u hu _ hN
  let K := P.toSubgroup ⊔ zpowers x
  by_cases hK : K = ⊤
  · exact Or.inl ⟨hf, P, x, 1, hP, hx, orderOf_one, by
      change K ⊔ zpowers (1 : G) = ⊤
      rw [hK, top_sup_eq]⟩
  have hPK : P.toSubgroup ≤ K := le_sup_left
  have hxK : x ∈ K := (show zpowers x ≤ K from le_sup_right) (mem_zpowers x)
  obtain ⟨j, hj⟩ := (show p ^ a ∣ Nat.card K by rw [← hP]; exact card_dvd_of_le hPK)
  have hj₀ : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ Nat.card_pos : 0 < p ^ a * j)
  have hprod := K.card_mul_index
  rw [hj, hG, hn, mul_assoc] at hprod
  have hmul := Nat.eq_of_mul_eq_mul_left hp₀ hprod
  have hi : K.index = m / j := by rw [← hmul, Nat.mul_div_cancel_left _ hj₀]
  have hjm : j < m := hmul ▸ lt_mul_of_one_lt_right hj₀ (one_lt_index_of_ne_top hK)
  have hqj : q ∣ j := by
    have hdiv := K.orderOf_dvd_natCard hxK
    rw [hx, hj] at hdiv
    exact (hq.dvd_mul.mp hdiv).resolve_left fun h =>
      hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
  let T := P.subtype hPK
  have hT : T.toSubgroup.index = j := by
    rw [index_eq_card_div, hj]
    have hc : Nat.card T = p ^ a := (Nat.card_congr (subgroupOfEquivOfLe hPK).toEquiv).trans hP
    rw [hc, Nat.mul_div_cancel_left _ hp₀]
  have hb : 1 < Nat.card (Sylow p K) := by
    by_contra! hl
    let : Subsingleton (Sylow p K) := Finite.card_le_one_iff_subsingleton.mp hl
    exact hout ((normal_subgroupOf_iff_le_normalizer hPK).mp T.normal_of_subsingleton hxK)
  have hfK := index_factorial K hK
  rw [hG, hi] at hfK
  rw [Step, socleFactoredDivisors_eq] at ht
  have htest := ht j (Nat.mem_divisors.mpr ⟨⟨K.index, hmul.symm⟩, by omega⟩)
    hjm hqj (fun _ => hfK)
  obtain ⟨b, hbd, hb₁, hbmod⟩ :
      ∃ b ∈ socleFactoredDivisors (if p ≠ 2 ∧ j % 4 = 2 then j / 2 else j),
        1 < b ∧ b ≡ 1 [MOD p] := by
    split
    · next h =>
      have hnt : Nontrivial (Sylow p K) := Finite.one_lt_card_iff_nontrivial.mp hb
      obtain ⟨Q, hQ⟩ := exists_ne T
      rw [← hT]
      exact sylow_count_dvd_of_index_two (P := T) (Q := Q) hQ.symm h.1 (hT ▸ h.2)
    · exact ⟨Nat.card (Sylow p K), socleFactoredDivisors_eq _ ▸
        Nat.mem_divisors.mpr ⟨hT ▸ T.card_dvd_index, hj₀.ne'⟩, hb, card_sylow_modEq_one p K⟩
  obtain ⟨he, hbad⟩ := htest b hbd hb₁ hbmod
  have hsmall : ∃ f : G →* Perm (Fin e), Function.Injective f := by
    rcases he with he | he
    · exact exists_embedding_perm_of_le he hf
    · exact exists_embedding_perm_of_le he (exists_embedding_of_simple_subgroup_index K hK hi)
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := G) r (hG ▸ hrn)
  obtain ⟨y, hy, hyK⟩ := prime_order_outside hr v hv K hK
  let L := K ⊔ zpowers y
  by_cases hL : L = ⊤
  · exact Or.inr (Or.inl ⟨hsmall, P, x, y, hP, hx, hy, hL⟩)
  have hstep := card_mul_prime_le_of_adjoin hr (show K ≤ L from le_sup_left) hy hyK
    ((show zpowers y ≤ L from le_sup_right) (mem_zpowers y))
  have hle : L.index ≤ m / j / r := by
    rw [← hi, Nat.le_div_iff_mul_le hr.pos, mul_comm]
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := K))
    rw [← mul_assoc, K.card_mul_index]
    exact (Nat.mul_le_mul_right _ hstep).trans_eq L.card_mul_index
  rcases hbad with hu | ⟨_, hu⟩
  · exact Or.inr (Or.inr (exists_embedding_perm_of_le (hle.trans hu)
      (exists_embedding_of_simple_subgroup_index L hL rfl)))
  exact (hu ((hG ▸ index_factorial L hL : n ∣ L.index.factorial).trans
    (Nat.factorial_dvd_factorial hle))).elim

end Erdos1160.SylowPartners

/-- info: 'Erdos1160.SylowPartners.models_or_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowPartners.models_or_small
