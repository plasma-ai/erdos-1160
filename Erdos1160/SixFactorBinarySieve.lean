module

public import Erdos1160.SixFactorSixteenCensus
import Erdos1160.NonsolvableOddTwentyOneSylowSeven
import all Erdos1160.Order1260SimpleDivisors

/-! # No nonabelian simple six-factor order has binary part at least sixteen -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The sign kernel of the eight-point Sylow action is proper and nontrivial at order 336. -/
theorem false_of_card_336_of_nonsolvable_simple (S : FiniteGrp.{0}) [IsSimpleGroup S]
    (hn : ¬ Group.IsSolvable S) (h : Nat.card S = 336) : False := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 S := default
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 48) h (by decide)
  have htest : ∀ t ∈ (48 : ℕ).divisors, t ≡ 1 [MOD 7] → t = 1 ∨ t = 8 := by decide +kernel
  have hcount : Nat.card (Sylow 7 S) = 8 :=
    (htest _ (Nat.mem_divisors.mpr ⟨hidx ▸ P.card_dvd_index, by decide⟩) (card_sylow_modEq_one 7 S)).resolve_left
      (false_of_unique_prime_sylow hn P hP)
  have hcore (N : Subgroup S) (hN : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hN
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right
    intro ht
    have htop : IsPGroup 2 (⊤ : Subgroup S) := ht ▸ hp
    let : Group.IsNilpotent S := (htop.of_equiv Subgroup.topEquiv).isNilpotent
    exact hn inferInstance
  obtain ⟨K, hK, _, h168, _⟩ := exists_sign_kernel_order_one_hundred_sixty_eight_of_card_three_hundred_thirty_six h hcount hn hcore
  let : K.Normal := hK
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
  · rw [hb, Subgroup.card_bot] at h168
    contradiction
  · rw [ht, Subgroup.card_top, h] at h168
    contradiction

theorem not_sixteen_dvd_of_nonsolvable_simple_length_six (S : FiniteGrp.{0}) [IsSimpleGroup S]
    (hn : ¬ Group.IsSolvable S) (h6 : (Nat.card S).primeFactorsList.length = 6) : ¬ 16 ∣ Nat.card S :=
  fun h16 => false_of_card_336_of_nonsolvable_simple S hn (card_eq_336_of_simple_length_six_of_sixteen_dvd S hn h6 h16)

/-- The simple type count is identically zero for every six-factor order divisible by sixteen. -/
theorem gWith_nonsolvable_simple_eq_zero_of_length_six_of_sixteen_dvd {d : ℕ}
    (h6 : d.primeFactorsList.length = 6) (h16 : 16 ∣ d) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d = 0 := by
  have he : {S : FiniteGrp.{0} | Nat.card S = d ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro S ⟨h, hs, hn⟩
    let : IsSimpleGroup S := hs
    have hns : ¬ Group.IsSolvable S := fun hh => hn ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hh⟩⟩
    exact not_sixteen_dvd_of_nonsolvable_simple_length_six S hns (h.symm ▸ h6) (h.symm ▸ h16)
  simp [gWith, he]

/-- Every actual exceptional direct factor has at least seven prime factors, or six with binary part at most eight. -/
theorem six_factor_terminal_binary_cases {D : FiniteGrp.{0}} (h : HasNoncatalogueSixFactor D) :
    ∃ (k : ℕ) (F : Fin (k + 1) → FiniteGrp.{0}), Nonempty (socle D ≃* (∀ i, F i)) ∧
      (∀ i, IsSimpleGroup (F i) ∧ ¬ IsMulCommutative (F i)) ∧
      ∃ i, ¬ IsAlternatingOrProjectiveTwoFactor (F i) ∧
        let d := Nat.card (F i)
        d ∣ Nat.card D ∧ 360 ≤ d ∧
          (7 ≤ d.primeFactorsList.length ∨ (d.primeFactorsList.length = 6 ∧ ordProj[2] d ≤ 8)) ∧
          3 ≤ d.primeFactors.card ∧ (8 ∣ d ∨ 12 ∣ d) ∧ FrobeniusSimpleOrderCondition d := by
  obtain ⟨k, F, he, hF, i, hc, hdiv, hlo, hlen, hpr, hb, hw⟩ := h
  let S := F i
  let d := Nat.card S
  let : IsSimpleGroup S := (hF i).1
  have hns : ¬ Group.IsSolvable S := fun hh => (hF i).2 ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hh⟩⟩
  have h336 : d ≠ 336 := false_of_card_336_of_nonsolvable_simple S hns
  have hsize : 360 ≤ d := by
    by_contra! hh
    have htest : ∀ x : Fin 360, 336 ≤ x.val → 6 ≤ x.val.primeFactorsList.length → 3 ≤ x.val.primeFactors.card →
        (8 ∣ x.val ∨ 12 ∣ x.val) → x.val = 336 := by decide +kernel
    exact h336 (htest ⟨d, hh⟩ hlo hlen hpr hb)
  refine ⟨k, F, he, hF, i, hc, hdiv, hsize, ?_, hpr, hb, hw⟩
  change 6 ≤ d.primeFactorsList.length at hlen
  by_cases h7 : 7 ≤ d.primeFactorsList.length
  · exact Or.inl h7
  have h6 : d.primeFactorsList.length = 6 := by omega
  have h16 := not_sixteen_dvd_of_nonsolvable_simple_length_six S hns h6
  have h4 : ¬ 4 ≤ d.factorization 2 := fun hh =>
    h16 ((Nat.pow_dvd_pow 2 hh).trans (Nat.ordProj_dvd d 2))
  exact Or.inr ⟨h6, Nat.pow_le_pow_right (by decide : 0 < 2) (show d.factorization 2 ≤ 3 by omega)⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_nonsolvable_simple_eq_zero_of_length_six_of_sixteen_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_simple_eq_zero_of_length_six_of_sixteen_dvd
