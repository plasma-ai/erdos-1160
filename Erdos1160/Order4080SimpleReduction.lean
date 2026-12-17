module

public import Erdos1160.Order4080MixedElements
import Erdos1160.Order1680SimpleNormalizers

/-!
# Simple-group Sylow counts at order 4080
-/

@[expose] public section

namespace Erdos1160

private theorem simple_sylow_index_ge_seventeen {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = 4080) (P : Sylow p G)
    (hP : 1 < Nat.card P ∧ Nat.card P < 4080) : 17 ≤ Nat.card (Sylow p G) := by
  let N := Subgroup.normalizer (P : Set G)
  have hproper : N ≠ ⊤ := by
    intro he
    let : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
    · rw [h, Subgroup.card_bot] at hP
      omega
    · rw [h, Subgroup.card_top, hG] at hP
      omega
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal N.normalCore).resolve_right fun h =>
    hproper (top_le_iff.mp (h ▸ N.normalCore_le))
  have hd := card_core_quotient_dvd_factorial N
  rw [hc, ← Subgroup.index_eq_card, Subgroup.index_bot, hG, ← P.card_eq_index_normalizer] at hd
  by_contra! h
  exact (by decide : ¬ 4080 ∣ Nat.factorial 16) (hd.trans (Nat.factorial_dvd_factorial (by omega)))

/-- The Sylow seventeen and Sylow five counts and centralizer orders are forced. -/
theorem order4080_simple_sylow_five_seventeen {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4080) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 17 G) = 120 ∧ Nat.card (Sylow 5 G) = 136 ∧
    (∀ P : Sylow 17 G, Nat.card (Subgroup.centralizer (P : Set G)) = 17) ∧
    (∀ P : Sylow 5 G, Nat.card (Subgroup.centralizer (P : Set G)) = 15) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h17P (P : Sylow 17 G) : Nat.card P = 17 ∧ P.index = 240 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)
  have h5P (P : Sylow 5 G) : Nat.card P = 5 ∧ P.index = 816 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 816) hG (by decide)
  let P : Sylow 17 G := default
  let Q : Sylow 5 G := default
  have h17test : ∀ d ∈ (240 : ℕ).divisors, 17 ≤ d → d ≡ 1 [MOD 17] → d = 120 := by decide +kernel
  have h5test : ∀ d ∈ (816 : ℕ).divisors, 17 ≤ d → d ≡ 1 [MOD 5] →
      d = 51 ∨ d = 136 ∨ d = 816 := by decide +kernel
  have h17 := h17test _ (Nat.mem_divisors.mpr ⟨(h17P P).2 ▸ P.card_dvd_index, by decide⟩)
    (simple_sylow_index_ge_seventeen hG P (by rw [(h17P P).1]; decide)) (card_sylow_modEq_one 17 G)
  have h5 : Nat.card (Sylow 5 G) = 136 := by
    rcases h5test _ (Nat.mem_divisors.mpr ⟨(h5P Q).2 ▸ Q.card_dvd_index, by decide⟩)
      (simple_sylow_index_ge_seventeen hG Q (by rw [(h5P Q).1]; decide)) (card_sylow_modEq_one 5 G)
      with h | h | h
    · exact (order4080_sylow_five_ne_fifty_one hG h17 h).elim
    · exact h
    · obtain ⟨he, hd, hp⟩ := order1680_prime_sylow_centralizer_arithmetic hns Q (h5P Q).1
      have hn := (Subgroup.normalizer (Q : Set G)).card_mul_index
      rw [← Q.card_eq_index_normalizer, h, hG] at hn
      have hh : Nat.card (Subgroup.normalizer (Q : Set G)) = 5 := by omega
      have hd5 : Nat.card Q.toSubgroup.normalizerMonoidHom.range ∣ 5 :=
        ⟨_, hh.symm.trans (he.symm.trans (Nat.mul_comm _ _))⟩
      exact (by have hh1 := Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 5 4) hd5 hd; omega)
  have cent {p n d c : ℕ} [Fact p.Prime] (R : Sylow p G) (hR : Nat.card R = p)
      (hn : Nat.card (Subgroup.normalizer (R : Set G)) = n)
      (ht : ∀ r ∈ n.divisors, 1 < r → r ∣ p - 1 → r = d)
      (hc : 0 < n ∧ 0 < d ∧ c * d = n) :
      Nat.card (Subgroup.centralizer (R : Set G)) = c := by
    obtain ⟨he, hd, hp⟩ := order1680_prime_sylow_centralizer_arithmetic hns R hR
    rw [hn] at he
    have hr := ht _ (Nat.mem_divisors.mpr ⟨⟨_, he.symm.trans (Nat.mul_comm _ _)⟩, hc.1.ne'⟩) hp hd
    rw [hr] at he
    exact Nat.eq_of_mul_eq_mul_right hc.2.1 (he.trans hc.2.2.symm)
  refine ⟨h17, h5, fun R => ?_, fun R => ?_⟩
  · apply cent (n := 34) (d := 2) R (h17P R).1 _ (by decide +kernel) (by decide)
    have hh := (Subgroup.normalizer (R : Set G)).card_mul_index
    rw [← R.card_eq_index_normalizer, h17, hG] at hh
    omega
  · apply cent (n := 30) (d := 2) R (h5P R).1 _ (by decide +kernel) (by decide)
    have hh := (Subgroup.normalizer (R : Set G)).card_mul_index
    rw [← R.card_eq_index_normalizer, h5, hG] at hh
    omega

end Erdos1160
