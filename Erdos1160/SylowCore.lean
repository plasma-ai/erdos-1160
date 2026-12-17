module

public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

open Equiv

namespace Erdos1160

variable {G : Type*} [Group G]

/-- The quotient by the core acts faithfully on the original cosets. -/
def coreQuotientAction (H : Subgroup G) : G ⧸ H.normalCore →* Perm (G ⧸ H) :=
  QuotientGroup.lift H.normalCore (MulAction.toPermHom G (G ⧸ H)) H.normalCore_eq_ker.le

theorem coreQuotientAction_injective (H : Subgroup G) : Function.Injective (coreQuotientAction H) :=
  (QuotientGroup.injective_lift_iff H.normalCore _ H.normalCore_eq_ker.le).2 H.normalCore_eq_ker

/-- The index of the original subgroup bounds the order of its core quotient. -/
theorem card_core_quotient_dvd_factorial [Finite G] (H : Subgroup G) :
    Nat.card (G ⧸ H.normalCore) ∣ H.index.factorial := by
  have h := Subgroup.card_dvd_of_injective (coreQuotientAction H) (coreQuotientAction_injective H)
  rwa [Nat.card_perm, ← H.index_eq_card] at h

variable [Finite G] {p : ℕ} [Fact p.Prime]

/-- Read off the order and index of a Sylow subgroup from a prime-power factorization. -/
theorem sylow_card_index_of_card_eq_prime_pow_mul (P : Sylow p G) {a k : ℕ}
    (hG : Nat.card G = p ^ a * k) (hk : ¬ p ∣ k) :
    Nat.card P = p ^ a ∧ P.index = k := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card P = p ^ a := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by
      rintro rfl
      exact hk (dvd_zero p)), Finsupp.add_apply, Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd hk, add_zero]
  have hprod := P.card_mul_index
  rw [hcard, hG] at hprod
  exact ⟨hcard, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hprod⟩

/-- At order `2^a * p` with `p` odd prime, the Sylow `p`-subgroup has order `p`. -/
theorem sylow_card_index_of_card_eq_two_pow_mul_prime (P : Sylow p G) (hp2 : p ≠ 2) {a : ℕ}
    (hG : Nat.card G = 2 ^ a * p) : Nat.card P = p ∧ P.index = 2 ^ a := by
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ 2 ^ a := fun hd =>
    hp2 (((Nat.dvd_prime Nat.prime_two).1 (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  have hG' : Nat.card G = p ^ 1 * 2 ^ a := by simpa only [pow_one, mul_comm] using hG
  simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P hG' hnd

/-- A normal Sylow subgroup of prime-power index gives a solvable group. -/
theorem isSolvable_of_normal_sylow_of_index_eq_prime_pow {q : ℕ} [Fact q.Prime]
    (P : Sylow p G) [(P : Subgroup G).Normal] {a : ℕ} (hP : P.index = q ^ a) : Group.IsSolvable G := by
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  have hQ : IsPGroup q (G ⧸ (P : Subgroup G)) := IsPGroup.of_card (P.index_eq_card.symm.trans hP)
  let : Group.IsNilpotent (G ⧸ (P : Subgroup G)) := hQ.isNilpotent
  exact Group.isSolvable_of_subgroup_quotient (P : Subgroup G)

/-- A unique odd-prime Sylow subgroup gives a solvable group at orders `2^a * p`. -/
theorem isSolvable_of_card_two_pow_mul_of_card_sylow_eq_one (hp2 : p ≠ 2) {a : ℕ}
    (hG : Nat.card G = 2 ^ a * p) (hcount : Nat.card (Sylow p G) = 1) : Group.IsSolvable G := by
  let P : Sylow p G := Classical.choice inferInstance
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.1 hcount.le
  let : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isSolvable_of_normal_sylow_of_index_eq_prime_pow P
    (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hG).2

/-- The Sylow core is a `p`-group, and so solvability is determined by the coset image. -/
theorem isSolvable_iff_sylow_core_quotient (P : Sylow p G) :
    Group.IsSolvable G ↔ Group.IsSolvable (G ⧸ P.normalCore) := by
  let : Group.IsNilpotent P.normalCore := (P.isPGroup'.to_le P.normalCore_le).isNilpotent
  exact (Group.isSolvable_iff_subgroup_quotient P.normalCore).trans (and_iff_right inferInstance)

/-- Factoring out the Sylow core preserves the prime-to-`p` part, and the coset
action constrains the remaining exponent by the index factorial. -/
theorem exists_card_sylow_core_quotient (P : Sylow p G) {a k : ℕ}
    (hG : Nat.card G = p ^ a * k) (hk : ¬ p ∣ k) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = p ^ b * k ∧ p ^ b * k ∣ k.factorial := by
  have hp : p.Prime := Fact.out
  obtain ⟨hP,hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hG hk
  obtain ⟨c,hcore⟩ := (P.isPGroup'.to_le P.normalCore_le).exists_card_eq
  have hca : c ≤ a := (Nat.pow_le_pow_iff_right hp.one_lt).1 (by
    rw [← hcore, ← hP]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion P.normalCore_le)
      (Subgroup.inclusion_injective P.normalCore_le))
  have hprod : p ^ c * Nat.card (G ⧸ P.normalCore) = p ^ c * (p ^ (a - c) * k) := calc
    _ = Nat.card G := by rw [← hcore, ← P.normalCore.index_eq_card, P.normalCore.card_mul_index]
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hca, hG]
  have hquot := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hprod
  refine ⟨a - c, Nat.sub_le _ _, hquot, ?_⟩
  simpa only [hquot, hindex] using card_core_quotient_dvd_factorial (P : Subgroup G)

end Erdos1160
