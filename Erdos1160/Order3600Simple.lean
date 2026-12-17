module

public import Erdos1160.Order3600Primitive
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.GroupTheory.Solvable

import all Erdos1160.SmallProperSylowFiveSquare
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order2700SimpleDivisors
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order1800Sylow

/-!
# Simple divisor orders at 3600
-/

public section

open Equiv MulAction Subgroup

namespace Erdos1160

/-- All proper subgroups in a putative simple group of order 3600 have
order below 275. The Sylow five intersection bound then gives a contradiction. -/
theorem not_isSimpleGroup_of_card_order3600 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 3600) : ¬ IsSimpleGroup G := by
  classical
  intro hsimple
  let : IsSimpleGroup G := hsimple
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hsmall (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card H < 275 := by
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun ht => hH (top_le_iff.mp (ht ▸ H.normalCore_le)))
    have hfac := card_core_quotient_dvd_factorial H
    rw [hcore, ← Subgroup.index_eq_card, Subgroup.index_bot, hG] at hfac
    by_contra! hlarge
    have hi := H.card_mul_index
    rw [hG] at hi
    have hlt : H.index < 14 := by
      by_contra! hn
      have hc := Nat.mul_le_mul hlarge hn
      omega
    have hi10 : 10 ≤ H.index := by
      by_contra! hn
      exact (by decide : ¬ 3600 ∣ Nat.factorial 9)
        (hfac.trans (Nat.factorial_dvd_factorial (by omega)))
    have hdvd : H.index ∣ 3600 := hG ▸ H.index_dvd_card
    have hdeg : H.index = 10 ∨ H.index = 12 := by
      have htest : ∀ i : Fin 14, 10 ≤ i.val → i.val ∣ 3600 → i.val = 10 ∨ i.val = 12 := by decide
      exact htest ⟨_, hlt⟩ hi10 hdvd
    let X := G ⧸ H
    let : Fintype X := Fintype.ofFinite X
    have hd : Nat.card X = 10 ∨ Nat.card X = 12 := H.index_eq_card ▸ hdeg
    let : IsPreprimitive G X := order3600_simple_action_preprimitive ((1 : G) : X) hd (by
      rw [hG]
      rcases hd with hd | hd <;> rw [hd] <;> decide)
    let f := MulAction.toPermHom G X
    have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
    let map : X →ₑ[f.rangeRestrict] X := ⟨id, fun _ _ => rfl⟩
    exact order3600_not_preprimitive_range hG hd f hf
      (IsPreprimitive.of_surjective (f := map) Function.surjective_id)
  let P : Sylow 5 G := default
  have hinfo (S : Sylow 5 G) : Nat.card S = 25 ∧ S.index = 144 :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) hG (by decide)
  have hti := card_sylow_modEq_one_of_trivial_intersections P
    (fun hx hp hq => sylow_five_eq_of_mem_of_small_proper_subgroups
      (by rw [hG]; decide) (fun S => (hinfo S).1) hsmall hx hp hq)
  rw [(hinfo P).1] at hti
  have hd : Nat.card (Sylow 5 G) ∣ 144 := (hinfo P).2 ▸ P.card_dvd_index
  have htest : ∀ d ∈ (144 : ℕ).divisors, d ≡ 1 [MOD 25] → d = 1 := by decide +kernel
  have hone := htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hti
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hP := (hinfo P).1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
  · rw [h, Subgroup.card_bot] at hP
    contradiction
  · rw [h, Subgroup.card_top, hG] at hP
    contradiction

/-- Simple factors of the socle at order 3600 have order 60, 360, or 720. -/
theorem card_cases_of_simple_dvd_3600 (S : FiniteGrp.{0}) [IsSimpleGroup S]
    (hns : ¬ Group.IsSolvable S) (hd : Nat.card S ∣ 3600) :
    Nat.card S = 60 ∨ Nat.card S = 360 ∨ Nat.card S = 720 := by
  have htest : ∀ d ∈ (3600 : ℕ).divisors, d ∣ 2400 ∨ d ∣ 2700 ∨ d = 360 ∨ d = 720 ∨ d = 1800 ∨ d = 3600 ∨ d.primeFactors.card ≤ 2 := by
    decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h | h | h | h
  · exact Or.inl (card_eq_sixty_of_simple_dvd_2400 S hns h)
  · exact Or.inl (card_eq_sixty_of_simple_dvd_2700 S hns h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · obtain ⟨K, hK, hcard⟩ := order1800_normal_five_or_twenty_five h
    let : K.Normal := hK
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
    · rw [hb, Subgroup.card_bot] at hcard
      omega
    · rw [ht, Subgroup.card_top, h] at hcard
      omega
  · exact (not_isSimpleGroup_of_card_order3600 h inferInstance).elim
  · exact (hns (isSolvable_of_primeFactors_card_le_two S h)).elim

end Erdos1160
