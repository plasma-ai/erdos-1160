module

public import Erdos1160.SolvablePrimePowerCore
public import Erdos1160.SelfCentralizingOddHall

import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Tactic.NormNum

/-!
# The solvable binary-core-free quotients at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

local instance solvableOddTwentyOnePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance solvableOddTwentyOnePrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance solvableOddTwentyOnePrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

variable {Q : Type*} [Group Q] [Finite Q]

private theorem oddTwentyOne_divisors {n : ℕ} (hn : n ∣ 21) :
    n = 1 ∨ n = 3 ∨ n = 7 ∨ n = 21 := by
  have h : ∀ k : Fin 22, k.val ∣ 21 → k.val = 1 ∨ k.val = 3 ∨ k.val = 7 ∨ k.val = 21 := by
    decide +kernel
  exact h ⟨n, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hn)⟩ hn

private theorem oddTwentyOne_sylow_card {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21)
    (S : Sylow 3 Q) (T : Sylow 7 Q) : Nat.card S = 3 ∧ Nat.card T = 7 := by
  have hs : Nat.card Q = 3 ^ 1 * (2 ^ u * 7) := by
    rw [hQ, pow_one, mul_left_comm, show (21 : ℕ) = 3 * 7 from rfl]
  have ht : Nat.card Q = 7 ^ 1 * (2 ^ u * 3) := by
    rw [hQ, pow_one, mul_left_comm, show (21 : ℕ) = 7 * 3 from rfl]
  have h3 : ¬ 3 ∣ 2 ^ u * 7 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 3 ∣ 7) h
  have h7 : ¬ 7 ∣ 2 ^ u * 3 := by
    intro h
    rcases Nat.prime_seven.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 7 ∣ 2) (Nat.prime_seven.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 7 ∣ 3) h
  exact ⟨(sylow_card_index_of_card_eq_prime_pow_mul S hs h3).1.trans (pow_one _),
    (sylow_card_index_of_card_eq_prime_pow_mul T ht h7).1.trans (pow_one _)⟩

private theorem oddTwentyOne_nilpotent_le_prime_cores {u : ℕ}
    (hQ : Nat.card Q = 2 ^ u * 21) (S : Sylow 3 Q) (T : Sylow 7 Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (N : Subgroup Q) [N.Normal] [Group.IsNilpotent N] :
    N ≤ S.normalCore ⊔ T.normalCore := by
  have hcop : (Nat.card N).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot N hcore)).symm
  have hN : Nat.card N ∣ 21 :=
    (hcop.pow_right u).dvd_of_dvd_mul_left (hQ ▸ N.card_subgroup_dvd_card)
  let A : Sylow 3 N := Classical.choice inferInstance
  let B : Sylow 7 N := Classical.choice inferInstance
  have hmap {p : ℕ} [Fact p.Prime] (V : Sylow p N) (W : Sylow p Q) :
      V.toSubgroup.map N.subtype ≤ W.normalCore := by
    let : V.toSubgroup.Characteristic := V.characteristic_of_normal inferInstance
    let : (V.toSubgroup.map N.subtype).Normal := inferInstance
    exact Subgroup.normal_le_normalCore.mpr ((V.isPGroup'.map N.subtype).le_sylow_of_normal W)
  let R := S.normalCore ⊔ T.normalCore
  have hA : A.toSubgroup ≤ R.subgroupOf N := fun x hx =>
    (show S.normalCore ≤ R from le_sup_left) (hmap A S (Subgroup.mem_map_of_mem N.subtype hx))
  have hB : B.toSubgroup ≤ R.subgroupOf N := fun x hx =>
    (show T.normalCore ≤ R from le_sup_right) (hmap B T (Subgroup.mem_map_of_mem N.subtype hx))
  have hcard : Nat.card A ∣ 3 ∧ Nat.card B ∣ 7 ∧ Nat.card A * Nat.card B = Nat.card N := by
    rw [A.card_eq_multiplicity, B.card_eq_multiplicity]
    rcases oddTwentyOne_divisors hN with h | h | h | h <;> rw [h] <;> decide +kernel
  have hd : Nat.card N ∣ Nat.card (R.subgroupOf N) := by
    rw [← hcard.2.2]
    exact (Nat.Coprime.of_dvd hcard.1 hcard.2.1 (by decide : Nat.Coprime 3 7)).mul_dvd_of_dvd_of_dvd
      (Subgroup.card_dvd_of_le hA) (Subgroup.card_dvd_of_le hB)
  have htop : R.subgroupOf N = ⊤ :=
    Subgroup.eq_top_of_le_card _ (Nat.le_of_dvd Nat.card_pos hd)
  intro x hx
  have hm : (⟨x, hx⟩ : N) ∈ R.subgroupOf N := by rw [htop]; exact Subgroup.mem_top _
  exact hm

/-- A solvable binary-core-free group of odd part twenty-one has a
self-centralizing cyclic normal subgroup of order seven or twenty-one. -/
theorem exists_cyclic_selfCentralizing_oddTwentyOne_core [Group.IsSolvable Q] {u : ℕ}
    (hQ : Nat.card Q = 2 ^ u * 21)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ R : Subgroup Q, R.Normal ∧ IsCyclic R ∧ (Nat.card R = 7 ∨ Nat.card R = 21) ∧
      Subgroup.centralizer (R : Set Q) = R := by
  let S : Sylow 3 Q := Classical.choice inferInstance
  let T : Sylow 7 Q := Classical.choice inferInstance
  obtain ⟨hS, hT⟩ := oddTwentyOne_sylow_card hQ S T
  let A := S.normalCore
  let B := T.normalCore
  let R := A ⊔ B
  have hA : Nat.card A ∣ 3 := by
    rw [← hS]
    exact Subgroup.card_dvd_of_le S.normalCore_le
  have hB : Nat.card B ∣ 7 := by
    rw [← hT]
    exact Subgroup.card_dvd_of_le T.normalCore_le
  have hcop := Nat.Coprime.of_dvd hA hB (by decide : Nat.Coprime 3 7)
  have hdis := Subgroup.disjoint_of_coprime_natCard hcop
  have hcomm (a : A) (b : B) : Commute (A.subtype a) (B.subtype b) :=
    Subgroup.commute_of_normal_of_disjoint A B inferInstance inferInstance hdis
      a.val b.val a.property b.property
  let f : A × B →* Q := MonoidHom.noncommCoprod A.subtype B.subtype hcomm
  have hf : Function.Injective f := Subgroup.mul_injective_of_disjoint hdis
  have hR : f.range = R := by
    rw [show f = MonoidHom.noncommCoprod A.subtype B.subtype hcomm from rfl,
      MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  let e : A × B ≃* R := (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hR)
  have hcyc : IsCyclic R := e.isCyclic.mp (Group.isCyclic_prod_iff.mpr
    ⟨isCyclic_of_card_dvd_prime hA, isCyclic_of_card_dvd_prime hB, hcop⟩)
  let : IsCyclic R := hcyc
  let : R.Normal := inferInstanceAs (A ⊔ B).Normal
  have hRord : Nat.card R ∣ 21 := calc
    Nat.card R = Nat.card A * Nat.card B := by
      rw [← Nat.card_congr e.toEquiv, Nat.card_prod]
    _ ∣ 21 := Nat.mul_dvd_mul hA hB
  have hcent : Subgroup.centralizer (R : Set Q) = R :=
    le_antisymm (centralizer_le_of_contains_normal_nilpotent R fun N hN hNil => by
      let : N.Normal := hN
      let : Group.IsNilpotent N := hNil
      exact oddTwentyOne_nilpotent_le_prime_cores hQ S T hcore N)
      (Subgroup.le_centralizer R)
  have hdiv := card_quotient_dvd_card_mulAut_of_selfCentralizing R hcent
  rw [IsCyclic.card_mulAut] at hdiv
  have h21 : 21 ∣ Nat.totient (Nat.card R) * Nat.card R := calc
    21 ∣ Nat.card Q := hQ.symm ▸ dvd_mul_left _ _
    _ = Nat.card (Q ⧸ R) * Nat.card R := R.card_eq_card_quotient_mul_card_subgroup
    _ ∣ _ := Nat.mul_dvd_mul_right hdiv _
  have hcases : Nat.card R = 7 ∨ Nat.card R = 21 := by
    rcases oddTwentyOne_divisors hRord with h | h | h | h
    · rw [h] at h21
      exact ((by decide : ¬ 21 ∣ Nat.totient 1 * 1) h21).elim
    · rw [h] at h21
      exact ((by decide : ¬ 21 ∣ Nat.totient 3 * 3) h21).elim
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨R, inferInstance, hcyc, hcases, hcent⟩

/-- A solvable binary-core-free group of odd part twenty-one has binary
exponent at most two and a normal Hall subgroup of order twenty-one. -/
theorem normal_hall_oddTwentyOne_and_exponent_le_two_of_solvable [Group.IsSolvable Q] {u : ℕ}
    (hQ : Nat.card Q = 2 ^ u * 21)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    u ≤ 2 ∧ ∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 21 := by
  obtain ⟨R, hRN, hCyc, hR, hCent⟩ := exists_cyclic_selfCentralizing_oddTwentyOne_core hQ hcore
  let : R.Normal := hRN
  let : IsCyclic R := hCyc
  have hd := card_quotient_dvd_card_mulAut_of_selfCentralizing R hCent
  rw [IsCyclic.card_mulAut] at hd
  have hmul := R.card_eq_card_quotient_mul_card_subgroup
  rcases hR with hR | hR
  · have hquot : Nat.card (Q ⧸ R) = 2 ^ u * 3 := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 7)
      rw [hQ, hR] at hmul
      rw [show (21 : ℕ) = 3 * 7 from rfl, ← mul_assoc] at hmul
      exact hmul.symm
    have hpow : 2 ^ u ∣ 2 := by
      have hc : 2 ^ u * 3 ∣ 2 * 3 := by
        simpa only [hR, hquot, show Nat.totient 7 = 2 * 3 by decide] using hd
      exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)).mp hc
    have hu : u ≤ 1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (show 2 ^ u ∣ 2 ^ 1 from hpow)
    let P : Sylow 3 (Q ⧸ R) := Classical.choice inferInstance
    have hPidx := (sylow_card_index_of_card_eq_two_pow_mul_prime P (by decide) hquot).2
    have hPcnt : Nat.card (Sylow 3 (Q ⧸ R)) ∣ 2 := (hPidx ▸ P.card_dvd_index).trans hpow
    have hone : Nat.card (Sylow 3 (Q ⧸ R)) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hPcnt with h | h
      · exact h
      · exact ((by decide : ¬ (2 : ℕ) ≡ 1 [MOD 3])
          (h ▸ card_sylow_modEq_one 3 (Q ⧸ R))).elim
    let : Subsingleton (Sylow 3 (Q ⧸ R)) := Finite.card_le_one_iff_subsingleton.mp hone.le
    let : P.toSubgroup.Normal := P.normal_of_subsingleton
    let H := P.toSubgroup.comap (QuotientGroup.mk' R)
    have hidx : H.index = 2 ^ u :=
      (P.toSubgroup.index_comap_of_surjective (QuotientGroup.mk'_surjective R)).trans hPidx
    have hH : Nat.card H = 21 := by
      have hc := H.card_mul_index
      rw [hidx, hQ, mul_comm (Nat.card H)] at hc
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos u) hc
    exact ⟨hu.trans (by decide), H, inferInstance, hH⟩
  · have hquot : Nat.card (Q ⧸ R) = 2 ^ u := by
      rw [hQ, hR] at hmul
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 21) hmul.symm
    have hpow : 2 ^ u ∣ 12 := by
      simpa only [hR, hquot, show Nat.totient 21 = 12 by decide] using hd
    have hu : u ≤ 2 := by
      by_contra! h
      exact (by decide : ¬ 2 ^ 3 ∣ (12 : ℕ))
        ((Nat.pow_dvd_pow 2 (by omega : 3 ≤ u)).trans hpow)
    exact ⟨hu, R, hRN, hR⟩

/-- The entire solvable binary-core-free case lies in the quotient orders
twenty-one, forty-two, and eighty-four, with a unique Sylow seven subgroup. -/
theorem card_and_sylow_seven_count_of_solvable_oddTwentyOne_core
    [Group.IsSolvable Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    (Nat.card Q = 21 ∨ Nat.card Q = 42 ∨ Nat.card Q = 84) ∧
      Nat.card (Sylow 7 Q) = 1 := by
  obtain ⟨hu, _⟩ := normal_hall_oddTwentyOne_and_exponent_le_two_of_solvable hQ hcore
  have horder : Nat.card Q = 21 ∨ Nat.card Q = 42 ∨ Nat.card Q = 84 := by
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl hQ
    · exact Or.inr (Or.inl hQ)
    · exact Or.inr (Or.inr hQ)
  let P : Sylow 7 Q := Classical.choice inferInstance
  let P3 : Sylow 3 Q := Classical.choice inferInstance
  have hP := (oddTwentyOne_sylow_card hQ P3 P).2
  have hidx : P.index = 2 ^ u * 3 := by
    have hmul := P.card_mul_index
    rw [hP, hQ, show (21 : ℕ) = 7 * 3 from rfl, mul_left_comm (2 ^ u) 7] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) hmul
  have hd : Nat.card (Sylow 7 Q) ∣ 12 := calc
    _ ∣ 2 ^ u * 3 := hidx ▸ P.card_dvd_index
    _ ∣ 2 ^ 2 * 3 := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hu) _
    _ = 12 := rfl
  have hm := card_sylow_modEq_one 7 Q
  have htest : ∀ k : Fin 13, k.val ∣ 12 → k.val ≡ 1 [MOD 7] → k.val = 1 := by
    decide +kernel
  exact ⟨horder, htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm⟩

end Erdos1160
