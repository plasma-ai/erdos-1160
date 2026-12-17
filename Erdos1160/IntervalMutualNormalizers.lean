module

public import Erdos1160.Order7560ThreeSylow

import all Erdos1160.Order7560ThreeSylow

/-!
# Counting mutual Sylow normalizers for prime powers

When a Sylow subgroup normalizes another and the fixed subgroup must
be the whole group acted on, both subgroups normalize each other.
In each normalizer the other Sylow subgroup then has the same stabilizer,
namely the intersection of the normalizers.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.ForcedNormalizer

open SeedThirteen

/-- The two Sylow counts inside the normalizers have a common stabilizer. -/
def Mutual (n p a r q b s : ℕ) : Prop :=
  q ^ b ∣ n / r ∧
    ∃ c ∈ (n / s / p ^ a).divisors, c ≡ 1 [MOD p] ∧
      ∃ d ∈ (n / r / q ^ b).divisors, d ≡ 1 [MOD q] ∧ n / s * d = n / r * c

instance (n p a r q b s : ℕ) : Decidable (Mutual n p a r q b s) := by
  unfold Mutual
  infer_instance

theorem mutual_of_fixed {G : Type} [Group G] [Finite G]
    {n p a q b : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hG : Nat.card G = n) (hP : ∀ P : Sylow p G, Nat.card P = p ^ a)
    (Q : Sylow q G) (hQ : Nat.card Q = q ^ b) (hd : ¬ p ∣ Nat.card (Sylow q G))
    (ht : ∀ t ∈ (q ^ b).divisors, q ^ b ≡ t [MOD p] → t = q ^ b) :
    Mutual n p a (Nat.card (Sylow p G)) q b (Nat.card (Sylow q G)) := by
  classical
  let N := normalizer (Q : Set G)
  let R : Sylow p N := default
  have hi : ¬ p ∣ (R.toSubgroup.map N.subtype).index := by
    rw [index_map_subtype]
    rw [Q.card_eq_index_normalizer] at hd
    exact fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim R.not_dvd_index hd
  let P := (R.isPGroup'.map N.subtype).toSylow hi
  have hPN : P.toSubgroup ≤ N := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hc := centralizes_of_fixed_divisor Q.toSubgroup P.toSubgroup P.isPGroup' hPN
    (by rwa [hQ])
  let M := normalizer (P : Set G)
  have hQM : Q.toSubgroup ≤ M :=
    (le_centralizer_iff.mp hc).trans (centralizer_le_normalizer _)
  have hN : n / Nat.card (Sylow q G) = Nat.card N := by
    rw [Q.card_eq_index_normalizer, ← hG, ← N.card_mul_index,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)]
  have hM : n / Nat.card (Sylow p G) = Nat.card M := by
    rw [P.card_eq_index_normalizer, ← hG, ← M.card_mul_index,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero M.index_ne_zero_of_finite)]
  rw [Mutual, hN, hM]
  refine ⟨hQ ▸ card_dvd_of_le hQM, ?_⟩
  let A := P.subtype hPN
  let B := Q.subtype hQM
  have hA : Nat.card A = p ^ a := (Nat.card_congr (subgroupOfEquivOfLe hPN).toEquiv).trans (hP P)
  have hB : Nat.card B = q ^ b := (Nat.card_congr (subgroupOfEquivOfLe hQM).toEquiv).trans hQ
  have hiA : A.index = Nat.card N / p ^ a := by rw [Subgroup.index_eq_card_div, hA]
  have hiB : B.index = Nat.card M / q ^ b := by rw [Subgroup.index_eq_card_div, hB]
  refine ⟨Nat.card (Sylow p N),
    Nat.mem_divisors.mpr ⟨hiA ▸ A.card_dvd_index, hiA ▸ A.toSubgroup.index_ne_zero_of_finite⟩,
    card_sylow_modEq_one p N, Nat.card (Sylow q M),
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

end Erdos1160.ForcedNormalizer

/-- info: 'Erdos1160.ForcedNormalizer.mutual_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ForcedNormalizer.mutual_of_fixed
