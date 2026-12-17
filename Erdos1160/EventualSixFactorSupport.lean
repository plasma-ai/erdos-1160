module

public import Erdos1160.EventualSixFactorRemainder
public import Erdos1160.SixFactorBinarySieve
import all Erdos1160.StrictHighFrobeniusFactors
import Erdos1160.Order3600Simple
import Erdos1160.SylowCore

/-! # The actual orders and simple factors supporting the eventual remainder -/

@[expose] public section

open Finset

namespace Erdos1160

theorem thirty_three_le_oddPart_of_mem_eventualRemainderAfterSolvableOrders {m n : ℕ}
    (hn : n ∈ eventualRemainderAfterSolvableOrders m) : 33 ≤ oddPart n := by
  classical
  obtain ⟨hI, h17, hchain, hp, hsq, _, hother⟩ := mem_filter.mp hn
  have hn0 : 0 < n := (mem_Ico.mp hI).1
  let q := oddPart n
  have hodd := odd_oddPart hn0.ne'
  by_contra! hlt
  have htest : ∀ i : Fin 33, 17 ≤ i.val → Odd i.val → i.val.Prime ∨ i.val = 21 ∨ i.val = 25 ∨ i.val = 27 := by decide +kernel
  rcases htest ⟨q, hlt⟩ h17 hodd with h | h | h | h
  · by_cases h2 : 2 ∣ n
    · exact hp ⟨h, h2⟩
    · have he := two_pow_mul_oddPart n
      rw [Nat.factorization_eq_zero_of_not_dvd h2, pow_zero, one_mul] at he
      have hchain' := PrimeCofactorChain.step (a := 0) (r := 2 ^ 0) h
        (by change q ≠ 2; change 17 ≤ q at h17; omega) (by simpa only [pow_zero] using h.one_lt) (.twoPow 0)
      have hqn : q = n := he
      exact hchain ⟨0, by simpa only [pow_zero, mul_one, hqn] using hchain'⟩
  · exact hother (Or.inl h)
  · exact hsq ⟨5, by decide, h⟩
  · exact hother (Or.inr (Or.inl h))

theorem nonsolvable_of_eventual_six_factor_remainder {a : ℕ → ℕ} {Q m n : ℕ} {G : FiniteGrp.{0}}
    (hn : n ∈ eventualRemainderAfterSolvableOrders m)
    (h : eventualSixFactorRemainderClass eventualRemainderAfterSolvableClasses a Q m n G) : ¬ Group.IsSolvable G :=
  fun hs => h.1.1.2.1 (Or.inr ⟨thirty_three_le_oddPart_of_mem_eventualRemainderAfterSolvableOrders hn, hs⟩)

/-- The actual quotient by the solvable radical divides the factorial of the odd part. -/
theorem card_radical_quotient_dvd_oddPart_factorial (G : FiniteGrp.{0}) :
    Nat.card (G ⧸ solvableRadical G) ∣ (oddPart (Nat.card G)).factorial := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 G := default
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  have hR := Subgroup.index_dvd_of_le (le_solvableRadical T.normalCore)
  rw [(solvableRadical G).index_eq_card, T.normalCore.index_eq_card] at hR
  have hidx := (sylow_card_index_of_card_eq_prime_pow_mul T (two_pow_mul_oddPart (Nat.card G)).symm
    (odd_oddPart Nat.card_pos.ne').not_two_dvd_nat).2
  exact hR.trans (hidx ▸ card_core_quotient_dvd_factorial T.toSubgroup)

/-- A bounded odd part survives only on the first eighty-two dyadic diagonals. -/
theorem bounded_odd_survivor_actual_height {P : ℕ → FiniteGrp.{0} → Prop} {a : ℕ → ℕ} {Q m n : ℕ} {G : FiniteGrp.{0}}
    (hn : 0 < n) (hnm : n < 2 ^ m) (hQ : oddPart n ≤ max Q (2 ^ 165))
    (h : eventualSixFactorRemainderClass P a Q m n G) :
    let q := oddPart n
    let t := m - (n.factorization 2 + 1)
    q.log2 ≤ t ∧ t ≤ 81 ∧ q.primeFactors.card ≤ 18 ∧ (t < 5 ∨ 2 * t ≤ 9 * q.primeFactors.card) := by
  let q := oddPart n
  let t := m - (n.factorization 2 + 1)
  have hq := odd_oddPart hn.ne'
  have hs : q.log2 ≤ t := by
    have hu : n.factorization 2 + q.log2 < m := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_add]
      exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq (two_pow_mul_oddPart n)).trans_lt hnm
    dsimp [t]
    omega
  have hh : t < max 5 (9 * q.primeFactors.card / 2 + 1) :=
    Nat.lt_of_not_ge (fun hh => h.1.2.1 ⟨hQ, hh⟩)
  have hc := six_mul_card_primeFactors_le_log2_add_twenty_seven hq
  change 6 * q.primeFactors.card ≤ q.log2 + 27 at hc
  change q.log2 ≤ t ∧ t ≤ 81 ∧ q.primeFactors.card ≤ 18 ∧ (t < 5 ∨ 2 * t ≤ 9 * q.primeFactors.card)
  omega

private theorem hasNoncatalogueSixFactor_of_light_complement (D : FiniteGrp.{0})
    (hrad : ∀ H : Subgroup D, H.Normal → Group.IsSolvable H → H = ⊥) {a : ℕ → ℕ} {m : ℕ}
    (h : ¬ HasEventualLightTerminal a m D) : HasNoncatalogueSixFactor D := by
  classical
  have hne : Nat.card D ≠ 1 := fun he => h ⟨0, D, ⟨MulEquiv.refl _⟩, Or.inl he⟩
  have hc : ¬ HasFiveFactorOrClassicalProductSocle D := fun hh => h ⟨6, hh⟩
  obtain ⟨k, F, ⟨e⟩, hF, _⟩ := hasNoncatalogueFrobeniusSocleFactor_of_radical_free D hrad hne
    (fun hh => h ⟨5, Or.inr hh⟩)
  have hcard : (∏ i, Nat.card (F i)) ∣ Nat.card D := by
    have he := Nat.card_congr e.toEquiv
    rw [Nat.card_pi] at he
    exact he ▸ (socle D).card_subgroup_dvd_card
  have hi : ∃ i, ¬ IsFiveFactorOrClassicalSocleFactor (F i) := by
    by_contra! hh
    exact hc ⟨D, ⟨MulEquiv.refl _⟩, k, fun i => Nat.card (F i), F, fun i => ⟨rfl, hh i⟩, hrad, ⟨e⟩⟩
  obtain ⟨i, hi⟩ := hi
  let : IsSimpleGroup (F i) := (hF i).1
  have hcat := fun he => hi (Or.inl he)
  have hgt : 6 ≤ (Nat.card (F i)).primeFactorsList.length := by
    by_contra! hh
    exact hi (Or.inr ⟨(hF i).1, (hF i).2, by omega⟩)
  obtain ⟨_, _, hpr, hd, hw⟩ := noncatalogue_simple_order_restrictions (F i) (hF i).2 hcat
  have hsize : 336 ≤ Nat.card (F i) := by
    by_contra! hh
    have htest : ∀ d : Fin 336, 6 ≤ d.val.primeFactorsList.length → 3 ≤ d.val.primeFactors.card →
        (8 ∣ d.val ∨ 12 ∣ d.val) → d.val = 240 := by decide +kernel
    have he := htest ⟨_, hh⟩ hgt hpr hd
    change Nat.card (F i) = 240 at he
    have hns : ¬ Group.IsSolvable (F i) := fun hs => (hF i).2 ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hx := card_cases_of_simple_dvd_3600 (F i) hns (by rw [he]; decide)
    omega
  exact ⟨k, F, ⟨e⟩, hF, i, hcat, (dvd_prod_of_mem (fun j => Nat.card (F j)) (mem_univ i)).trans hcard,
    hsize, hgt, hpr, hd, hw⟩

/-- Outside the bounded diagonals, a survivor has an actual exceptional direct factor of its radical quotient socle. -/
theorem actual_socle_factor_of_eventual_six_factor_remainder {P : ℕ → FiniteGrp.{0} → Prop}
    {a : ℕ → ℕ} {Q m n : ℕ} {G : FiniteGrp.{0}} (hG : Nat.card G = n) (hnm : n < 2 ^ m)
    (h : eventualSixFactorRemainderClass P a Q m n G) (hrow : 7 * n.factorization 2 ≤ 5 * m ∨ 165 ≤ (oddPart n).log2) :
    HasNoncatalogueSixFactor (FiniteGrp.of (G ⧸ solvableRadical G)) := by
  by_cases hl : 7 * n.factorization 2 ≤ 5 * m
  · exact hasNoncatalogueSixFactor_of_light_complement _ (quotient_solvableRadical_no_solvable_normal_subgroup G)
      (fun hh => h.1.2.2.2 ⟨hl, hh⟩)
  · have hs := hrow.resolve_left hl
    have hhigh : ¬ highBinaryHeavySixFactorClass a m n G := fun hh => h.2 ⟨⟨hs, by omega⟩, Or.inl hh⟩
    have hstrict := (strictHighAfterTerminalPermutationClass_iff hG hnm hs).mpr (fun hh => hhigh (Or.inl (Or.inl hh)))
    exact hasNoncatalogueSixFactor_of_strict_complement hstrict.1 (fun hh => hhigh (Or.inr hh))

end Erdos1160
