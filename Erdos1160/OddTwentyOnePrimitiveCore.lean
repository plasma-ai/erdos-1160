module

public import Erdos1160.SylowCore

import Erdos1160.External.Burnside.Burnside
public import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# Primitivity of the remaining odd-part-twenty-one core quotients
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOnePrimitiveCorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOnePrimitiveCorePrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance oddTwentyOnePrimitiveCorePrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem binary_and_odd_divisor_of_dvd_binary_mul_twenty_one
    {d u : ℕ} (h : d ∣ 2 ^ u * 21) :
    ∃ v k : ℕ, d = 2 ^ v * k ∧ (k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 21) := by
  obtain ⟨a, k, ha, hk, hmul⟩ := Nat.dvd_mul.mp h
  obtain ⟨v, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  have htest : ∀ k : Fin 22, k.val ∣ 21 →
      k.val = 1 ∨ k.val = 3 ∨ k.val = 7 ∨ k.val = 21 := by decide +kernel
  exact ⟨v, k, hmul.symm, htest ⟨k, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hk)⟩ hk⟩

private theorem solvable_of_dvd_binary_mul_twenty_one_of_forbidden_prime
    {G : Type*} [Group G] [Finite G] {u : ℕ}
    (h : Nat.card G ∣ 2 ^ u * 21) (hsmall : (¬ 3 ∣ Nat.card G) ∨ (¬ 7 ∣ Nat.card G)) :
    Group.IsSolvable G := by
  obtain ⟨v, k, hcard, hk⟩ := binary_and_odd_divisor_of_dvd_binary_mul_twenty_one h
  rcases hk with rfl | rfl | rfl | rfl
  · exact burnside_solvable (p := 2) (q := 2) (b := 0) hcard
  · exact burnside_solvable (p := 2) (q := 3) (b := 1) hcard
  · exact burnside_solvable (p := 2) (q := 7) (b := 1) hcard
  · have hd : 21 ∣ Nat.card G := hcard.symm ▸ Nat.dvd_mul_left _ _
    exact (hsmall.elim (fun h => h ((by decide : 3 ∣ 21).trans hd))
      (fun h => h ((by decide : 7 ∣ 21).trans hd))).elim

/-- A nonsolvable binary-core-free group of order `2 ^ u * 21` with `u ≥ 5`
has a maximal Sylow two subgroup. -/
theorem isCoatom_sylow_two_of_nonsolvable_odd_twenty_one
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (P : Sylow 2 Q)
    (hQ : Nat.card Q = 2 ^ u * 21) (hu : 5 ≤ u) (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    IsCoatom P.toSubgroup := by
  classical
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P hQ (by decide)).2
  refine ⟨fun h => by rw [h, Subgroup.index_top] at hP; contradiction, ?_⟩
  intro H hPH
  by_contra hH
  have hHd : H.index ∣ 21 := hP ▸ Subgroup.index_dvd_of_le hPH.le
  have hH1 : 1 < H.index := H.one_lt_index_of_ne_top hH
  have hH21 : H.index < 21 := hP ▸ Subgroup.index_strictAnti hPH
  have htest : ∀ k : Fin 21, 1 < k.val → k.val ∣ 21 → k.val = 3 ∨ k.val = 7 := by
    decide +kernel
  have hidx : H.index = 3 ∨ H.index = 7 := htest ⟨H.index, hH21⟩ hH1 hHd
  let K := H.normalCore
  have hprod : Nat.card K * Nat.card (Q ⧸ K) = 2 ^ u * 21 := by
    rw [← K.index_eq_card, K.card_mul_index, hQ]
  have hKdvd : Nat.card K ∣ 2 ^ u * 21 := hprod ▸ Nat.dvd_mul_right _ _
  have hIdvd : Nat.card (Q ⧸ K) ∣ 2 ^ u * 21 := hprod ▸ Nat.dvd_mul_left _ _
  have hidxI : H.index ∣ Nat.card (Q ⧸ K) :=
    K.index_eq_card ▸ Subgroup.index_dvd_of_le H.normalCore_le
  have hpK {p : ℕ} (hcop : Nat.Coprime p 2) (hpd : ¬ p ^ 2 ∣ 21)
      (hpi : p ∣ Nat.card (Q ⧸ K)) : ¬ p ∣ Nat.card K := by
    intro hpk
    have hpow : p ^ 2 ∣ 2 ^ u * 21 := hprod ▸ (pow_two p).symm ▸ Nat.mul_dvd_mul hpk hpi
    exact hpd (((hcop.pow_left 2).pow_right u).dvd_of_dvd_mul_left hpow)
  have hKsolv : Group.IsSolvable K := by
    apply solvable_of_dvd_binary_mul_twenty_one_of_forbidden_prime hKdvd
    rcases hidx with h3 | h7
    · exact Or.inl (hpK (p := 3) (by decide) (by decide) (h3 ▸ hidxI))
    · exact Or.inr (hpK (p := 7) (by decide) (by decide) (h7 ▸ hidxI))
  have hI : ¬ Group.IsSolvable (Q ⧸ K) := fun hIsolv =>
    hNS ((Group.isSolvable_iff_subgroup_quotient K).mpr ⟨hKsolv, hIsolv⟩)
  have h3I : 3 ∣ Nat.card (Q ⧸ K) := Classical.byContradiction fun h =>
    hI (solvable_of_dvd_binary_mul_twenty_one_of_forbidden_prime hIdvd (Or.inl h))
  have h7I : 7 ∣ Nat.card (Q ⧸ K) := Classical.byContradiction fun h =>
    hI (solvable_of_dvd_binary_mul_twenty_one_of_forbidden_prime hIdvd (Or.inr h))
  have h3K := hpK (p := 3) (by decide) (by decide) h3I
  have h7K := hpK (p := 7) (by decide) (by decide) h7I
  obtain ⟨v, k, hcard, hk⟩ := binary_and_odd_divisor_of_dvd_binary_mul_twenty_one hKdvd
  have hk1 : k = 1 := by
    have hd : k ∣ Nat.card K := hcard.symm ▸ Nat.dvd_mul_left _ _
    rcases hk with rfl | rfl | rfl | rfl
    · rfl
    · exact (h3K hd).elim
    · exact (h7K hd).elim
    · exact (h3K ((by decide : 3 ∣ 21).trans hd)).elim
  have hbot : K = ⊥ := hcore K inferInstance (IsPGroup.of_card (by simpa only [hk1, mul_one] using hcard))
  have hcardI : Nat.card (Q ⧸ K) = 2 ^ u * 21 := by
    simpa only [(K.eq_bot_iff_card).mp hbot, one_mul] using hprod
  have hd := (card_core_quotient_dvd_factorial H).trans
    (Nat.factorial_dvd_factorial (show H.index ≤ 7 by
      rcases hidx with h | h
      · exact h ▸ (by decide : 3 ≤ 7)
      · exact h ▸ (by decide : 7 ≤ 7)))
  change Nat.card (Q ⧸ K) ∣ Nat.factorial 7 at hd
  rw [hcardI] at hd
  exact (by decide : ¬ 2 ^ 5 ∣ Nat.factorial 7)
    ((Nat.pow_dvd_pow 2 hu).trans ((Nat.dvd_mul_right _ _).trans hd))

/-- The degree-twenty-one action on the Sylow two cosets of a nonsolvable
binary-core-free group with binary exponent at least five is primitive. -/
theorem isPreprimitive_sylow_two_coset_of_nonsolvable_odd_twenty_one
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (P : Sylow 2 Q)
    (hQ : Nat.card Q = 2 ^ u * 21) (hu : 5 ≤ u) (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    MulAction.IsPreprimitive Q (Q ⧸ P.toSubgroup) := by
  have hp := isCoatom_sylow_two_of_nonsolvable_odd_twenty_one P hQ hu hNS hcore
  let X := Q ⧸ P.toSubgroup
  have hx : Nat.card X = 21 := P.index_eq_card.symm.trans
    (sylow_card_index_of_card_eq_prime_pow_mul P hQ (by decide)).2
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by rw [hx]; decide)
  exact (MulAction.isCoatom_stabilizer_iff_preprimitive Q ((1 : Q) : X)).mp
    ((MulAction.stabilizer_quotient P.toSubgroup).symm ▸ hp)

end Erdos1160

/-- info: 'Erdos1160.isPreprimitive_sylow_two_coset_of_nonsolvable_odd_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isPreprimitive_sylow_two_coset_of_nonsolvable_odd_twenty_one
