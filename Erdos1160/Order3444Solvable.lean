module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.PrimeSylowElements
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order1980SylowEleven

/-!
# Solvability at order 3444

The Sylow normalizers force too many elements of orders three, seven and
forty-one in a nonsolvable simple group of order 3444.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem forced_prime_sylow_count {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p m s : ℕ} [Fact p.Prime] (hn : ¬ Group.IsSolvable G) (P : Sylow p G)
    (hP : Nat.card (P : Subgroup G) = p) (hi : P.index = m)
    (hc : ∀ k ∈ m.divisors, k ≡ 1 [MOD p] → k = 1 ∨ k = s) :
    Nat.card (Sylow p G) = s :=
  (hc _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, hi ▸ P.toSubgroup.index_ne_zero_of_finite⟩)
    (card_sylow_modEq_one p G)).resolve_left (false_of_unique_prime_sylow hn P hP)

private theorem not_dvd_card_normalizer_of_reciprocal {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (P : Sylow p G) (hP : Nat.card (P : Subgroup G) = p)
    (hcop : q.Coprime (p - 1)) (hQ : ∀ Q : Sylow q G, Nat.card (Q : Subgroup G) = q)
    (hn : ∀ Q : Sylow q G, ¬ p ∣ Nat.card (normalizer (Q : Set G))) :
    ¬ q ∣ Nat.card (normalizer (P : Set G)) := by
  intro hd
  let H := normalizer (P : Set G)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) q hd
  let C := zpowers (x : G)
  have hc : Nat.card C = q := (Nat.card_zpowers (x : G)).trans ((Subgroup.orderOf_coe x).trans hx)
  have hle : C ≤ H := zpowers_le.mpr x.property
  have hz : C ≤ centralizer (P : Set G) :=
    le_centralizer_of_coprime_prime_normalizer P.toSubgroup C hP hle (hc.symm ▸ hcop)
  have hq : IsPGroup q C := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  obtain ⟨Q, hCQ⟩ := hq.exists_le_sylow
  have he : C = Q.toSubgroup := eq_of_le_of_card_ge hCQ (by rw [hc, hQ Q])
  have hQC : Q.toSubgroup ≤ centralizer (P : Set G) := he ▸ hz
  have hPN : P.toSubgroup ≤ normalizer (Q : Set G) :=
    (le_centralizer_iff.mp hQC).trans (centralizer_le_normalizer _)
  exact hn Q (hP ▸ card_dvd_of_le hPN)

private theorem order3444_simple_contradiction (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 3444) (hn : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  have h3 (P : Sylow 3 G) : Nat.card (P : Subgroup G) = 3 ∧ P.index = 1148 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1148) hG (by decide)
  have h7 (P : Sylow 7 G) : Nat.card (P : Subgroup G) = 7 ∧ P.index = 492 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 492) hG (by decide)
  have h41 (P : Sylow 41 G) : Nat.card (P : Subgroup G) = 41 ∧ P.index = 84 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 84) hG (by decide)
  have hc7 : Nat.card (Sylow 7 G) = 246 :=
    forced_prime_sylow_count hn default (h7 default).1 (h7 default).2 (by decide +kernel)
  have hc41 : Nat.card (Sylow 41 G) = 42 :=
    forced_prime_sylow_count hn default (h41 default).1 (h41 default).2 (by decide +kernel)
  have hn7 (Q : Sylow 7 G) : Nat.card (normalizer (Q : Set G)) = 14 := by
    have h := (normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer, hc7, hG] at h
    omega
  have hn41 (Q : Sylow 41 G) : Nat.card (normalizer (Q : Set G)) = 82 := by
    have h := (normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer, hc41, hG] at h
    omega
  let P : Sylow 3 G := default
  let N := normalizer (P : Set G)
  have hnot7 : ¬ 7 ∣ Nat.card N := not_dvd_card_normalizer_of_reciprocal P (h3 P).1 (by decide)
    (fun Q => (h7 Q).1) (fun Q => by rw [hn7 Q]; decide)
  have hnot41 : ¬ 41 ∣ Nat.card N := not_dvd_card_normalizer_of_reciprocal P (h3 P).1 (by decide)
    (fun Q => (h41 Q).1) (fun Q => by rw [hn41 Q]; decide)
  have hdiv : Nat.card N ∣ 3444 := hG ▸ N.card_subgroup_dvd_card
  have htest : ∀ k ∈ (3444 : ℕ).divisors, ¬ 7 ∣ k → ¬ 41 ∣ k → k ≤ 12 := by decide +kernel
  have hsmall := htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hnot7 hnot41
  have hprod := N.card_mul_index
  change Nat.card N * (normalizer (P : Set G)).index = _ at hprod
  rw [← P.card_eq_index_normalizer, hG] at hprod
  have hbound := Nat.mul_le_mul_right (Nat.card (Sylow 3 G)) hsmall
  rw [hprod] at hbound
  have hc3 : 287 ≤ Nat.card (Sylow 3 G) := by omega
  let A (p : ℕ) : Set G := {x | orderOf x = p}
  have hA3 : 574 ≤ (A 3).ncard := (Nat.mul_le_mul_right 2 hc3).trans
    (sylow_card_mul_pred_le_card_orderOf (fun Q => (h3 Q).1))
  have hA7 : 1476 ≤ (A 7).ncard := by
    have h := sylow_card_mul_pred_le_card_orderOf (fun Q => (h7 Q).1)
    rwa [hc7] at h
  have hA41 : 1680 ≤ (A 41).ncard := by
    have h := sylow_card_mul_pred_le_card_orderOf (fun Q => (h41 Q).1)
    rwa [hc41] at h
  have hdis {a b : ℕ} (hab : a ≠ b) : Disjoint (A a) (A b) :=
    Set.disjoint_left.mpr fun _ (ha : _ = a) (hb : _ = b) => hab (ha.symm.trans hb)
  have hdis' : Disjoint (A 3 ∪ A 7) (A 41) := disjoint_sup_left.mpr ⟨hdis (by decide), hdis (by decide)⟩
  have hsum := Set.ncard_le_card ((A 3 ∪ A 7) ∪ A 41)
  rw [Set.ncard_union_eq hdis', Set.ncard_union_eq (hdis (by decide : 3 ≠ 7)), hG] at hsum
  omega

/-- Every group whose order divides 3444 is solvable. -/
theorem isSolvable_of_card_dvd_order3444 (G : FiniteGrp.{0}) (hG : Nat.card G ∣ 3444) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hH hs
  let : IsSimpleGroup H := hs
  by_cases he : Nat.card H = 3444
  · exact Classical.byContradiction (order3444_simple_contradiction H he)
  have hcert : ∀ m ∈ (3444 : ℕ).divisors, m ≠ 3444 → m.primeFactors.card ≤ 2 ∨
      ∃ p ∈ m.primeFactors, m.factorization p = 1 ∧
        ∀ d ∈ (m / p ^ m.factorization p).divisors, d ≡ 1 [MOD p] →
          d = 1 ∨ (m / d).Coprime (p - 1) := by decide +kernel
  rcases hcert _ (Nat.mem_divisors.mpr ⟨hH.trans hG, by decide⟩) he with htwo | ⟨p, hp, ha, hall⟩
  · exact isSolvable_of_primeFactors_card_le_two H htwo
  by_contra hn
  obtain ⟨d, hd, hm, hgt, _, hc⟩ := exists_simple_sylow_count hn rfl hp
  rcases hall d hd hm with h | h
  · omega
  · exact (hc ha).1 h

/-- No nonsolvable isomorphism class contributes at order 3444. -/
theorem gWith_order3444_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 3444 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 3444 ∧ ¬ Group.IsSolvable G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro G ⟨hG, hns⟩
    exact hns (isSolvable_of_card_dvd_order3444 G (hG.symm ▸ dvd_rfl))
  simp [gWith, he]

end Erdos1160
