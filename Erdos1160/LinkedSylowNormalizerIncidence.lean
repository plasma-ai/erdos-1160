module

public import Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The normalizer in a subgroup embeds in the ambient normalizer of the
same Sylow subgroup, yielding a divisibility constraint on its index. -/
theorem exists_normalizer_incidence_divisor {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (H : Subgroup G) (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hd : p ∣ Nat.card H) : ∃ c ∈ (Nat.card H / p).divisors,
      c ≡ 1 [MOD p] ∧ ∃ P : Sylow p G, Nat.card H / c ∣ Nat.card (normalizer (P : Set G)) := by
  classical
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := H) p hd
  let R := zpowers (y : G)
  have hR : Nat.card R = p := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe y).trans hy)
  have hpow : IsPGroup p R := IsPGroup.of_card (n := 1) (by simpa using hR)
  obtain ⟨P,hRP⟩ := hpow.exists_le_sylow
  have heq : R = P.toSubgroup := eq_of_le_of_card_ge hRP (by rw [hR,hP P])
  have hPH : P.toSubgroup ≤ H := heq ▸ zpowers_le.mpr y.property
  let A := P.subtype hPH
  have hA : Nat.card A = p := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P)
  have hi : A.index = Nat.card H / p := by rw [Subgroup.index_eq_card_div,hA]
  let M := normalizer (P : Set G)
  refine ⟨Nat.card (Sylow p H),Nat.mem_divisors.mpr ⟨hi ▸ A.card_dvd_index,hi ▸ A.toSubgroup.index_ne_zero_of_finite⟩,
    card_sylow_modEq_one p H,P,?_⟩
  have hcard := (normalizer (A : Set H)).card_mul_index
  rw [← A.card_eq_index_normalizer] at hcard
  rw [← hcard,Nat.mul_div_cancel _ Nat.card_pos]
  change Nat.card (normalizer (P.toSubgroup.subgroupOf H : Set H)) ∣ Nat.card M
  rw [← subgroupOf_normalizer_eq hPH]
  let K := M.subgroupOf H
  have hle : K.map H.subtype ≤ M := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz
  exact (card_map_of_injective H.subtype_injective (K := K)) ▸ card_dvd_of_le hle

/-- For coprime automorphism order, both Sylow counts in a normalizer pair
satisfy the Sylow congruence. Otherwise the embedded normalizer still divides. -/
def linkedSylowIncidence (n p q r s : ℕ) : Prop :=
  p ∣ n / s → if p.Coprime (q - 1) then
    ∃ c ∈ (n / s / p).divisors, c ≡ 1 [MOD p] ∧
      ∃ b ∈ (n / r / q).divisors, b ≡ 1 [MOD q] ∧ n / s * b = n / r * c
  else ∃ c ∈ (n / s / p).divisors, c ≡ 1 [MOD p] ∧ n / s / c ∣ n / r

instance (n p q r s : ℕ) : Decidable (linkedSylowIncidence n p q r s) := by
  unfold linkedSylowIncidence
  infer_instance

theorem linkedSylowIncidence_of_actual {G : Type} [Group G] [Finite G] {n p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hN : ∀ P : Sylow p G, Nat.card (normalizer (P : Set G)) = n / Nat.card (Sylow p G))
    (Q : Sylow q G) (hQ : Nat.card Q = q)
    (hM : Nat.card (normalizer (Q : Set G)) = n / Nat.card (Sylow q G)) :
    linkedSylowIncidence n p q (Nat.card (Sylow p G)) (Nat.card (Sylow q G)) := by
  intro hd
  split
  next hcop =>
    obtain ⟨c,hc,hcm,P,b,hb,hbm,he⟩ :=
      exists_normalizer_incidence_of_coprime_primes Q hQ hP hcop (hM ▸ hd)
    exact ⟨c,hM ▸ hc,hcm,b,hN P ▸ hb,hbm,by simpa only [hN P,hM] using he⟩
  next =>
    obtain ⟨c,hc,hcm,P,he⟩ :=
      exists_normalizer_incidence_divisor (normalizer (Q : Set G)) hP (hM ▸ hd)
    exact ⟨c,hM ▸ hc,hcm,by simpa only [hN P,hM] using he⟩

end Erdos1160
