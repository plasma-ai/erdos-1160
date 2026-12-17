module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order1680RadicalFree
import Erdos1160.SylowCore

/-!
# Radical quotients from the Sylow actions at orders 2352 and 3000
-/

@[expose] public section

namespace Erdos1160

private theorem isSolvable_of_card_dvd_294 {K : Type} [Group K] [Finite K]
    (hK : Nat.card K ∣ 294) : Group.IsSolvable K := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 K := default
  have hd := P.card_dvd_index.trans (P.index_dvd_card.trans hK)
  have test : ∀ s ∈ (294 : ℕ).divisors, s ≡ 1 [MOD 7] → s = 1 := by decide +kernel
  have hs := test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 7 K)
  let : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup K).Normal := P.normal_of_subsingleton
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  apply (Group.isSolvable_iff_subgroup_quotient (P : Subgroup K)).mpr
  refine ⟨inferInstance, isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (K ⧸ P.toSubgroup)) ?_⟩
  change (Nat.card (K ⧸ P.toSubgroup)).primeFactors.card ≤ 2
  rw [← P.index_eq_card]
  have hq : ∀ s ∈ (294 : ℕ).divisors, ¬ 7 ∣ s → s.primeFactors.card ≤ 2 := by decide +kernel
  exact hq _ (Nat.mem_divisors.mpr ⟨P.index_dvd_card.trans hK, by decide⟩) P.not_dvd_index

/-- A normal Sylow subgroup, or a solvable core in its normalizer, bounds the
order of the quotient by the solvable radical. -/
theorem radical_quotient_dvd_of_sylow_normalizer {p a m s b : ℕ} [Fact p.Prime]
    (G : FiniteGrp.{0}) (hG : Nat.card G = p ^ a * m) (hp : ¬ p ∣ m)
    (hs : ∀ k ∈ m.divisors, k ≡ 1 [MOD p] → k = 1 ∨ k = s)
    (hm : m ∣ b) (hb : Nat.gcd (p ^ a * m) s.factorial ∣ b)
    (hn : ∀ K : FiniteGrp.{0}, Nat.card K ∣ (p ^ a * m) / s → Group.IsSolvable K) :
    Nat.card (G ⧸ solvableRadical G) ∣ b := by
  let P : Sylow p G := default
  have hidx := (sylow_card_index_of_card_eq_prime_pow_mul P hG hp).2
  have hd := P.card_dvd_index.trans (dvd_of_eq hidx)
  rw [← Subgroup.index_eq_card]
  rcases hs _ (Nat.mem_divisors.mpr ⟨hd, fun h => hp (h ▸ dvd_zero p)⟩)
      (card_sylow_modEq_one p G) with h | h
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    exact (Subgroup.index_dvd_of_le (le_solvableRadical P.toSubgroup)).trans ((dvd_of_eq hidx).trans hm)
  · let H := Subgroup.normalizer (P : Set G)
    have hi : H.index = s := P.card_eq_index_normalizer.symm.trans h
    have hH : Nat.card H = (p ^ a * m) / s := by
      rw [← hG, ← hi, ← H.card_mul_index, Nat.mul_div_cancel]
      rw [H.index_eq_card]
      exact Nat.card_pos
    let : Group.IsSolvable H.normalCore := hn (FiniteGrp.of H.normalCore)
      ((Subgroup.card_dvd_of_le H.normalCore_le).trans (dvd_of_eq hH))
    have hdvd : H.normalCore.index ∣ s.factorial := by
      rw [H.normalCore.index_eq_card, ← hi]
      exact card_core_quotient_dvd_factorial H
    exact (Subgroup.index_dvd_of_le (le_solvableRadical H.normalCore)).trans
      ((Nat.dvd_gcd (hG ▸ H.normalCore.index_dvd_card) hdvd).trans hb)

private theorem radical_quotient_dvd_336 (G : FiniteGrp.{0}) (hG : Nat.card G = 2352) :
    Nat.card (G ⧸ solvableRadical G) ∣ 336 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact radical_quotient_dvd_of_sylow_normalizer (p := 7) (a := 2) (m := 48) (s := 8)
    G hG (by decide) (by decide +kernel) (by decide) (by decide) (fun _ h => isSolvable_of_card_dvd_294 h)

private theorem radical_quotient_dvd_120 (G : FiniteGrp.{0}) (hG : Nat.card G = 3000) :
    Nat.card (G ⧸ solvableRadical G) ∣ 120 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply radical_quotient_dvd_of_sylow_normalizer (p := 5) (a := 3) (m := 24) (s := 6)
    G hG (by decide) (by decide +kernel) (by decide) (by decide)
  intro K hK
  have h : ∀ k ∈ (500 : ℕ).divisors, k.primeFactors.card ≤ 2 := by decide +kernel
  exact isSolvable_of_primeFactors_card_le_two K (h _ (Nat.mem_divisors.mpr ⟨hK, by decide⟩))

private theorem radical_quotient_mem_of_dvd_1680 (G : FiniteGrp.{0}) (hNS : ¬ Group.IsSolvable G)
    (hd : Nat.card (G ⧸ solvableRadical G) ∣ 1680) :
    Nat.card (G ⧸ solvableRadical G) ∈ ({60, 120, 168, 336} : Finset ℕ) := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hn : ¬ Group.IsSolvable Q := by
    intro h
    let : Group.IsSolvable (G ⧸ R) := h
    exact hNS (Group.isSolvable_of_subgroup_quotient R)
  have hcard : 1 < Nat.card Q := by
    by_contra! h
    let : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp h
    exact hn inferInstance
  have hbot : solvableRadical (G ⧸ R) = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G _ inferInstance inferInstance
  exact order1680_radical_free_terminal_orders Q hd hcard hbot

/-- The nonsolvable radical quotients at order 2352 have order 168 or 336. -/
theorem order2352_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2352)
    (hNS : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 168 G ∨ HasSolvableRadicalQuotientOrder 336 G := by
  have hd := radical_quotient_dvd_336 G hG
  have h := radical_quotient_mem_of_dvd_1680 G hNS (hd.trans (by decide))
  have test : ∀ d ∈ ({60, 120, 168, 336} : Finset ℕ), d ∣ 336 → d = 168 ∨ d = 336 := by decide
  exact test _ h hd

/-- The nonsolvable radical quotients at order 3000 have order 60 or 120. -/
theorem order3000_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 3000)
    (hNS : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 60 G ∨ HasSolvableRadicalQuotientOrder 120 G := by
  have hd := radical_quotient_dvd_120 G hG
  have h := radical_quotient_mem_of_dvd_1680 G hNS (hd.trans (by decide))
  have test : ∀ d ∈ ({60, 120, 168, 336} : Finset ℕ), d ∣ 120 → d = 60 ∨ d = 120 := by decide
  exact test _ h hd

end Erdos1160

/--
info: 'Erdos1160.radical_quotient_dvd_of_sylow_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.radical_quotient_dvd_of_sylow_normalizer

/--
info: 'Erdos1160.order2352_radical_quotient_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2352_radical_quotient_cover

/--
info: 'Erdos1160.order3000_radical_quotient_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3000_radical_quotient_cover
