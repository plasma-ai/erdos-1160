module

public import Erdos1160.RepeatedPrimeCycleNormalizer
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order3960RadicalQuotients

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

/-- Each prime-order Sylow subgroup inside a second Sylow normalizer commutes with
the marked Sylow subgroup when its order is coprime to the automorphism order.
The common normalizer then counts both orientations of the pair. -/
theorem exists_normalizer_incidence_of_coprime_primes
    {G : Type} [Group G] [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (Q : Sylow q G) (hQ : Nat.card Q = q) (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hcop : p.Coprime (q - 1)) (hd : p ∣ Nat.card (normalizer (Q : Set G))) :
    ∃ c ∈ (Nat.card (normalizer (Q : Set G)) / p).divisors,
      c ≡ 1 [MOD p] ∧ ∃ P : Sylow p G, ∃ b ∈ (Nat.card (normalizer (P : Set G)) / q).divisors,
        b ≡ 1 [MOD q] ∧ Nat.card (normalizer (Q : Set G)) * b =
          Nat.card (normalizer (P : Set G)) * c := by
  classical
  let N := normalizer (Q : Set G)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := N) p hd
  let R := zpowers (y : G)
  have hR : Nat.card R = p := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe y).trans hy)
  let hpow : IsPGroup p R := IsPGroup.of_card (n := 1) (by simpa using hR)
  obtain ⟨P, hRP⟩ := hpow.exists_le_sylow
  have heq : R = P.toSubgroup := eq_of_le_of_card_ge hRP (by rw [hR, hP P])
  have hPN : P.toSubgroup ≤ N := heq ▸ zpowers_le.mpr y.property
  let f := Q.toSubgroup.normalizerMonoidHom
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  have haut : Nat.card (MulAut Q) = q - 1 := by
    rw [IsCyclic.card_mulAut, hQ, Nat.totient_prime (Fact.out : q.Prime)]
  have hval : f y = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
    (hy ▸ orderOf_map_dvd f y) (haut ▸ orderOf_dvd_natCard (f y)))
  have hcen : (y : G) ∈ centralizer (Q : Set G) := by
    have hh : y ∈ Q.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hval
    rwa [Subgroup.normalizerMonoidHom_ker] at hh
  let M := normalizer (P : Set G)
  have hQM : Q.toSubgroup ≤ M := by
    intro z hz
    change z ∈ normalizer (P : Set G)
    rw [← show (R : Set G) = (P : Set G) from congrArg SetLike.coe heq]
    apply mem_normalizer_iff_map_conj_eq.mpr
    change (zpowers (y : G)).map (MulAut.conj z).toMonoidHom = zpowers (y : G)
    rw [MonoidHom.map_zpowers]
    have he : z * (y : G) = (y : G) * z := Subgroup.mem_centralizer_iff.mp hcen z hz
    change zpowers (z * (y : G) * z⁻¹) = zpowers (y : G)
    rw [he, mul_inv_cancel_right]
  let A := P.subtype hPN
  let B := Q.subtype hQM
  have hA : Nat.card A = p := (Nat.card_congr (subgroupOfEquivOfLe hPN).toEquiv).trans (hP P)
  have hB : Nat.card B = q := (Nat.card_congr (subgroupOfEquivOfLe hQM).toEquiv).trans hQ
  have hiA : A.index = Nat.card N / p := by rw [Subgroup.index_eq_card_div, hA]
  have hiB : B.index = Nat.card M / q := by rw [Subgroup.index_eq_card_div, hB]
  refine ⟨Nat.card (Sylow p N), Nat.mem_divisors.mpr ⟨hiA ▸ A.card_dvd_index, hiA ▸ A.toSubgroup.index_ne_zero_of_finite⟩,
    card_sylow_modEq_one p N, P, Nat.card (Sylow q M),
    Nat.mem_divisors.mpr ⟨hiB ▸ B.card_dvd_index, hiB ▸ B.toSubgroup.index_ne_zero_of_finite⟩,
    card_sylow_modEq_one q M, ?_⟩
  let K := M ⊓ N
  have hdA : (normalizer (A : Set N)) = K.subgroupOf N := by
    change normalizer (P.toSubgroup.subgroupOf N : Set N) = _
    rw [← subgroupOf_normalizer_eq hPN]
    ext x
    change x.val ∈ M ↔ x.val ∈ M ∧ x.val ∈ N
    simp [x.property]
  have hdB : (normalizer (B : Set M)) = K.subgroupOf M := by
    change normalizer (Q.toSubgroup.subgroupOf M : Set M) = _
    rw [← subgroupOf_normalizer_eq hQM]
    ext x
    change x.val ∈ N ↔ x.val ∈ M ∧ x.val ∈ N
    simp [x.property]
  have hNA := (normalizer (A : Set N)).card_mul_index
  rw [← A.card_eq_index_normalizer, hdA,
    Nat.card_congr (subgroupOfEquivOfLe (show K ≤ N from inf_le_right)).toEquiv] at hNA
  have hMB := (normalizer (B : Set M)).card_mul_index
  rw [← B.card_eq_index_normalizer, hdB,
    Nat.card_congr (subgroupOfEquivOfLe (show K ≤ M from inf_le_left)).toEquiv] at hMB
  change Nat.card N * Nat.card (Sylow q M) = Nat.card M * Nat.card (Sylow p N)
  rw [← hNA, ← hMB]
  ac_rfl

/-- Necessary restrictions on the actual count of Sylow subgroups of prime order.
The cutoff limits which repeated-cycle divisors the certificate evaluates. -/
def primeSylowIncidenceConditions (cutoff n p r : ℕ) : Prop :=
  1 < r ∧ r ≡ 1 [MOD p] ∧ (32 < r ∨ n ∣ r.factorial) ∧ ¬ (n / r).Coprime (p - 1) ∧
    (r = p + 1 → n / r ∣ p * (p - 1)) ∧
    (let k := (r - 1) / p
     1 < k → k ≤ cutoff → r = k * p + 1 → (n / r) * 2 ∣ p ^ k * k.factorial * (p - 1))

instance (cutoff n p r : ℕ) : Decidable (primeSylowIncidenceConditions cutoff n p r) := by
  unfold primeSylowIncidenceConditions
  infer_instance

private theorem actual_incidence_conditions {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p a : ℕ} (cutoff : ℕ) [Fact p.Prime] (hn : 2 < n) (hG : Nat.card G = n)
    (he : n = p * a) (hnp : ¬ p ∣ a) (hns : ¬ Group.IsSolvable G) (P : Sylow p G) :
    let r := Nat.card (Sylow p G)
    Nat.card P = p ∧ Nat.card (normalizer (P : Set G)) = n / r ∧
      r ∈ a.divisors ∧ primeSylowIncidenceConditions cutoff n p r := by
  classical
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let r := Nat.card X
  let N := normalizer (P : Set G)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := a)
    (by simpa using hG.trans he) hnp
  rw [pow_one] at hP
  have hpos : 0 < r := Nat.card_pos
  have hr : 1 < r := lt_of_le_of_ne (by omega) (Ne.symm (false_of_unique_prime_sylow hns P hP))
  have hf : Function.Injective f := injective_sylow_action_of_simple hr
  have hN : Nat.card N = n / r := by
    have hh : Nat.card N * r = n := by
      rw [show r = N.index from P.card_eq_index_normalizer, card_mul_index, hG]
    rw [← hh, Nat.mul_div_cancel _ hpos]
  refine ⟨hP, hN, Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, hi ▸ P.toSubgroup.index_ne_zero_of_finite⟩,
    hr, card_sylow_modEq_one p G, Or.inr ?_,
    (fun h => false_of_coprime_prime_sylow_normalizer hns P hP (hN.symm ▸ h)), ?_, ?_⟩
  · have h := card_dvd_of_injective f hf
    rwa [Nat.card_perm, hG] at h
  · intro h
    let C := P.toSubgroup.map f
    have hC : Nat.card C = p := (card_map_of_injective hf).trans hP
    rw [← hN, ← card_map_of_injective (K := N) hf]
    exact (card_dvd_of_le (le_normalizer_map f (H := P.toSubgroup))).trans
      (card_normalizer_prime_perm_succ_dvd (Fact.out : p.Prime) (Nat.card_eq_fintype_card.symm.trans h) C hC)
  · intro k hk _ h
    rw [← hN]
    exact two_mul_card_normalizer_dvd_of_repeated_sylow_cycles P hP hk h (hG ▸ hn)

/-- The two Sylow normalizer orders must have a common pair stabilizer. -/
theorem false_of_prime_sylow_incidence_test {n p q a b : ℕ} (cutoff : ℕ) (hn : 2 < n)
    (hp : p.Prime) (hq : q.Prime) (hep : n = p * a) (heq : n = q * b)
    (hap : ¬ p ∣ a) (hbq : ¬ q ∣ b) (hcop : p.Coprime (q - 1))
    (ht : ∀ r ∈ a.divisors, primeSylowIncidenceConditions cutoff n p r →
      ∀ s ∈ b.divisors, primeSylowIncidenceConditions cutoff n q s →
      p ∣ n / s ∧ ∀ c ∈ (n / s / p).divisors, c ≡ 1 [MOD p] →
        ∀ d ∈ (n / r / q).divisors, d ≡ 1 [MOD q] → n / s * d ≠ n / r * c)
    (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let P₀ : Sylow p G := default
  let Q : Sylow q G := default
  have hP (P : Sylow p G) := actual_incidence_conditions cutoff hn hG hep hap hns P
  obtain ⟨hQ, hN, hs, hsc⟩ := actual_incidence_conditions cutoff hn hG heq hbq hns Q
  obtain ⟨hd, hbad⟩ := ht _ (hP P₀).2.2.1 (hP P₀).2.2.2 _ hs hsc
  obtain ⟨c, hc, hm, P, d, hd, hm', he⟩ := exists_normalizer_incidence_of_coprime_primes
    Q hQ (fun P => (hP P).1) hcop (hN.symm ▸ hd)
  have hM := (hP P).2.1
  rw [hN] at hc he
  rw [hM] at hd he
  exact hbad c hc hm d hd hm' he

end Erdos1160
