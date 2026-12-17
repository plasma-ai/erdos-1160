module

public import Erdos1160.TwicePrimeModels
public import Erdos1160.SharedSylowPrimeIndex
import Erdos1160.CyclicQuotientNormalSylowTwo
import all Erdos1160.Order7560ThreeSylow

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFifteen

/-- Two distinct binary Sylow subgroups exclude the cyclic model of the quotient. -/
theorem dihedral_prime_quotient_of_distinct_binary_sylows
    {H : Type*} [Group H] [Finite H] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (K : Subgroup H) [K.Normal] (hK : IsPGroup 2 K)
    (hcard : Nat.card (H ⧸ K) = 2 * p) (P Q : Sylow 2 H) (hne : P ≠ Q) :
    Nonempty ((H ⧸ K) ≃* DihedralGroup p) := by
  rcases order_twice_prime_models hp hp2 (H ⧸ K) hcard with ⟨⟨e⟩⟩ | h
  · have hc : IsCyclic (H ⧸ K) := isCyclic_of_surjective e.symm e.symm.surjective
    obtain ⟨T, hT⟩ := exists_normal_sylow_two_of_cyclic_quotient K hK hc
    let : Unique (Sylow 2 H) := Sylow.unique_of_normal T hT
    exact False.elim (hne (Subsingleton.elim P Q))
  · exact h

/-- The normalizer of a shared subgroup of order 32 has a dihedral quotient of
order 10 or 14, or has index 13. -/
theorem order29120_shared_normalizer_cases
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 29120)
    (h13 : ∀ S : Sylow 13 G, Nat.card (normalizer (S : Set G)) = 52)
    (P Q : Sylow 2 G) (hne : P ≠ Q) (R : Subgroup G) (hR : Nat.card R = 32)
    (hRP : R ≤ P) (hRQ : R ≤ Q) :
    let H := normalizer (R : Set G)
    let K := R.subgroupOf H
    (Nat.card H = 320 ∧ Nonempty ((H ⧸ K) ≃* DihedralGroup 5)) ∨
    (Nat.card H = 448 ∧ Nonempty ((H ⧸ K) ≃* DihedralGroup 7)) ∨ H.index = 13 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := normalizer (R : Set G)
  let K := R.subgroupOf H
  have hK : Nat.card K = 32 :=
    (Nat.card_congr (subgroupOfEquivOfLe R.le_normalizer).toEquiv).trans hR
  have h64 (T : Sylow 2 G) : Nat.card T = 64 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 6) (k := 455) hG (by decide)).1
  have hle (T : Sylow 2 G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    have hr : Nat.card (R.subgroupOf T.toSubgroup) = 32 :=
      (Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv).trans hR
    apply (normal_subgroupOf_iff_le_normalizer hRT).mp
    apply normal_of_index_eq_two
    rw [index_eq_card_div, hr, h64]
  let P' := P.subtype (hle P hRP)
  let Q' := Q.subtype (hle Q hRQ)
  have hn : P' ≠ Q' := fun h => hne (Sylow.subtype_injective h)
  have ht : P.toSubgroup < H := lt_of_le_of_ne (hle P hRP) fun he => by
    apply hne
    exact (Sylow.ext (eq_of_le_of_card_ge ((hle Q hRQ).trans_eq he.symm)
      ((h64 P).trans (h64 Q).symm).le)).symm
  have hlo : 64 < Nat.card H := h64 P ▸ card_lt_of_lt ht
  have hn13 : ¬ 13 ∣ Nat.card H := by
    apply SeedThirteen.not_dvd_normalizer_of_fixed_divisor R
    · intro S
      exact (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 2240) hG (by decide)).1
    · intro S
      rw [h13, hR]
      decide
    · rw [hR]
      decide +kernel
  have hprod : Nat.card H * H.index = 29120 := H.card_mul_index.trans hG
  have hd455 : H.index ∣ 455 := by
    have hidx := relIndex_mul_index (hle P hRP)
    have h455 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 455) hG (by decide)).2
    exact ⟨P.toSubgroup.relIndex H, (hidx.trans h455).symm.trans (mul_comm _ _)⟩
  have cases : Nat.card H = 320 ∨ Nat.card H = 448 ∨ H.index = 13 := by
    have hbound : ∀ i ∈ (455 : ℕ).divisors, 64 < 29120 / i → ¬ 13 ∣ 29120 / i →
        29120 / i = 320 ∨ 29120 / i = 448 ∨ i = 13 := by decide +kernel
    have hv : 29120 / H.index = Nat.card H := by
      rw [← hprod, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
    simpa only [hv] using hbound H.index (Nat.mem_divisors.mpr ⟨hd455, by decide⟩)
      (hv ▸ hlo) (hv ▸ hn13)
  have hquot := K.card_mul_index
  rw [K.index_eq_card, hK] at hquot
  rcases cases with h | h | h
  · exact Or.inl ⟨h, dihedral_prime_quotient_of_distinct_binary_sylows (by decide) (by decide)
      K (IsPGroup.of_card (n := 5) hK) (by omega) P' Q' hn⟩
  · exact Or.inr (Or.inl ⟨h, dihedral_prime_quotient_of_distinct_binary_sylows (by decide) (by decide)
      K (IsPGroup.of_card (n := 5) hK) (by omega) P' Q' hn⟩)
  · exact Or.inr (Or.inr h)

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.order29120_shared_normalizer_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.order29120_shared_normalizer_cases
