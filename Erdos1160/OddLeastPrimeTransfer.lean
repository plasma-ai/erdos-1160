module

public import Erdos1160.PrimeSquareAutOrder
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Transfer

import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink
import Mathlib.Tactic.Ring

/-!
# Normal complements for least-prime Sylow subgroups of odd prime-square order
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem not_dvd_prime_square_aut_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpOdd : Odd p) (hqOdd : Odd q) (hpq : p < q) :
    ¬ q ∣ (p ^ 2 - 1) * (p ^ 2 - p) := by
  have hp2 := hp.two_le
  have hgap : p + 1 < q := by
    obtain ⟨i, hi⟩ := hpOdd
    obtain ⟨j, hj⟩ := hqOdd
    omega
  have hsubOne : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.sub_eq_iff_eq_add (Nat.succ_le_of_lt (pow_pos (Nat.succ_pos r) _))]
    simp only [Nat.succ_eq_add_one]
    ring
  have hsubSelf : p ^ 2 - p = p * (p - 1) := by
    rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
  have hno (s : ℕ) (hs : 0 < s) (hsq : s < q) : ¬ q ∣ s :=
    fun hd => (not_le_of_gt hsq) (Nat.le_of_dvd hs hd)
  rw [hsubOne, hsubSelf, hq.dvd_mul, hq.dvd_mul, hq.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨hno _ (by omega) (by omega), hno _ (by omega) hgap⟩,
    not_or.mpr ⟨hno _ hp.pos hpq, hno _ (by omega) (by omega)⟩⟩

/-- In an odd-order group, a Sylow subgroup of order `p ^ 2` for the least
prime divisor `p` is centralized by its normalizer. -/
theorem least_prime_sylow_normalizer_le_centralizer_of_card_prime_sq
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hp : (Nat.card G).minFac = p) (ho : Odd (Nat.card G)) (hcard : Nat.card P = p ^ 2) :
    normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  let z := C.relIndex N
  have hAut : z ∣ Nat.card (MulAut P) := by
    have h := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [normalizerMonoidHom_ker, ← index, ← relIndex] at h
  have hAutOrder : Nat.card (MulAut P) ∣ (p ^ 2 - 1) * (p ^ 2 - p) := by
    let e : Shrink.{0} P ≃* P := Shrink.mulEquiv
    rw [← Nat.card_congr (MulAut.congr e).toEquiv]
    exact card_mulAut_prime_square_dvd (Fact.out : p.Prime) ((Nat.card_congr e.toEquiv).trans hcard)
  have hzP : z ∣ (P : Subgroup G).index :=
    (relIndex_dvd_of_le_left N P.le_centralizer).trans (relIndex_dvd_index_of_le le_normalizer)
  have hz : z = 1 := by
    by_contra hz
    let q := z.minFac
    have hq : q.Prime := Nat.minFac_prime hz
    have hqP : q ∣ (P : Subgroup G).index := (Nat.minFac_dvd z).trans hzP
    have hqdvd : q ∣ Nat.card G := hqP.trans (P : Subgroup G).index_dvd_card
    have hpdvd : p ∣ Nat.card G := hp ▸ Nat.minFac_dvd (Nat.card G)
    have hpq : p ≤ q := hp ▸ Nat.minFac_le_of_dvd hq.two_le hqdvd
    have hneq : p ≠ q := by
      intro heq
      rw [← heq] at hqP
      exact P.not_dvd_index hqP
    exact not_dvd_prime_square_aut_order Fact.out hq (ho.of_dvd_nat hpdvd)
      (ho.of_dvd_nat hqdvd) (lt_of_le_of_ne hpq hneq)
      ((Nat.minFac_dvd z).trans (hAut.trans hAutOrder))
  exact relIndex_eq_one.mp hz

/-- The least-prime Sylow subgroup has a normal complement if its order is
`p` or `p ^ 2`. The target of the transfer is solvable. -/
theorem exists_least_prime_sylow_normal_complement {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hp : (Nat.card G).minFac = p)
    (ho : Odd (Nat.card G)) (hcard : Nat.card P = p ∨ Nat.card P = p ^ 2) :
    ∃ f : G →* P, f.ker.IsComplement' P ∧ Group.IsSolvable P := by
  have hcentral : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
    rcases hcard with h | h
    · exact (isCyclic_of_prime_card h).normalizer_le_centralizer hp
    · exact least_prime_sylow_normalizer_le_centralizer_of_card_prime_sq P hp ho h
  have hsolv : Group.IsSolvable P := by
    let : IsMulCommutative P := by
      rcases hcard with h | h
      · exact (isCyclic_of_prime_card h).isMulCommutative
      · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq h
    infer_instance
  exact ⟨MonoidHom.transferSylow P hcentral,
    MonoidHom.ker_transferSylow_isComplement' P hcentral, hsolv⟩

end Erdos1160

/-- info: 'Erdos1160.exists_least_prime_sylow_normal_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_least_prime_sylow_normal_complement
