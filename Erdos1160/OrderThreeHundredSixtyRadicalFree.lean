module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Sylow

import Erdos1160.FourSylowThree
import Erdos1160.NineSolvable
import Erdos1160.OrderOneHundredEightyNoFullFive
import Erdos1160.PrimeOddPartSolvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# The solvable radical at order 360

A group of order 360 with no nontrivial solvable normal subgroup is simple.
The action on six Sylow five subgroups gives the alternating group on six
points. With thirty-six Sylow five subgroups, a proper nontrivial normal
subgroup would have order 180 and the same Sylow five count.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- The possible Sylow five counts at order 360. -/
theorem order_three_hundred_sixty_sylow_five_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 360) :
    Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨ Nat.card (Sylow 5 G) = 36 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 72 := hP.2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 5 G
  have hc : ∀ d : Fin 73, d.val ∣ 72 → d.val % 5 = 1 →
      d.val = 1 ∨ d.val = 6 ∨ d.val = 36 := by decide +kernel
  exact hc ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm

private theorem isSolvable_of_card_dvd_seventy_two {G : Type*} [Group G] [Finite G]
    (h : Nat.card G ∣ 72) : Group.IsSolvable G := by
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 2 ^ 3 * 3 ^ 2 from h)
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  interval_cases b
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card (by simpa only [pow_zero, mul_one] using he) :
      IsPGroup 2 G).isNilpotent
    infer_instance
  · exact isSolvable_of_card_two_pow_mul_of_small_odd_prime (p := 3) (Or.inl rfl)
      (by simpa only [pow_one] using he)
  · exact isSolvable_of_card_two_pow_mul_nine he

private theorem dvd_seventy_two_of_dvd_three_hundred_sixty {n : ℕ}
    (hd : n ∣ 360) (h5 : ¬ 5 ∣ n) : n ∣ 72 := by
  obtain ⟨c, d, hc, hd', rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show n ∣ 72 * 5 from hd)
  rcases (Nat.dvd_prime Nat.prime_five).mp hd' with rfl | rfl
  · simpa only [mul_one] using hc
  · exact (h5 (dvd_mul_left _ _)).elim

private theorem isSimpleGroup_of_card_sylow_five_eq_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 360) (hS : Nat.card (Sylow 5 G) = 6)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : IsSimpleGroup G := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  let u := MulAction.toPermHom G (Sylow 5 G)
  have hKnd : ¬ 5 ∣ Nat.card u.ker := not_dvd_card_sylow_action_ker_of_card_eq_prime
    (fun Q => by
      simpa only [pow_one] using
        (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 72) hG (by decide)).1)
    (by rw [hS]; decide)
  have hK : u.ker = ⊥ := hrad _ inferInstance
    (isSolvable_of_card_dvd_seventy_two (dvd_seventy_two_of_dvd_three_hundred_sixty
      (hG ▸ u.ker.card_subgroup_dvd_card) hKnd))
  let e : Sylow 5 G ≃ Fin 6 := (Finite.equivFin _).trans (finCongr hS)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e.permCongrHom.injective.comp ((u.ker_eq_bot_iff).mp hK)
  let E := MonoidHom.ofInjective hf
  have hcard : Nat.card f.range = 360 := (Nat.card_congr E.toEquiv).symm.trans hG
  have hindex : f.range.index = 2 := by
    rw [f.range.index_eq_card_div, Nat.card_perm, Nat.card_fin, hcard]
    decide +kernel
  let : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  exact (E.trans (MulEquiv.subgroupCongr (Perm.eq_alternatingGroup_of_index_eq_two hindex))).isSimpleGroup

private theorem sylow_five_le_of_normal_of_five_dvd {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 360) (N : Subgroup G) [N.Normal]
    (h5 : 5 ∣ Nat.card N) (P : Sylow 5 G) : (P : Subgroup G) ≤ N := by
  have hQ : ¬ 5 ∣ Nat.card (G ⧸ N) := by
    intro h
    have hm := N.card_mul_index
    rw [N.index_eq_card, hG] at hm
    exact (by decide : ¬ 5 * 5 ∣ 360) (hm ▸ Nat.mul_dvd_mul h5 h)
  let f := QuotientGroup.mk' N
  let R := (P : Subgroup G).map f
  have hR : Nat.card R = 1 := by
    obtain ⟨b, hb⟩ := (P.isPGroup'.map f).exists_card_eq
    change Nat.card R = 5 ^ b at hb
    cases b with
    | zero => simpa only [pow_zero] using hb
    | succ b => exact (hQ ((dvd_pow_self 5 (Nat.succ_ne_zero b)).trans
        (hb ▸ R.card_subgroup_dvd_card))).elim
  have hle : (P : Subgroup G) ≤ f.ker :=
    (Subgroup.map_eq_bot_iff (H := (P : Subgroup G))).mp (R.eq_bot_of_card_eq hR)
  change (P : Subgroup G) ≤ (QuotientGroup.mk' N).ker at hle
  rwa [QuotientGroup.ker_mk'] at hle

private theorem no_proper_normal_of_card_sylow_five_eq_thirty_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 360) (hS : Nat.card (Sylow 5 G) = 36)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : IsSimpleGroup G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  constructor
  intro N hN
  let : N.Normal := hN
  by_cases h5 : 5 ∣ Nat.card N
  · right
    by_contra hnt
    let P : Sylow 5 G := default
    let Q := P.subtype (sylow_five_le_of_normal_of_five_dvd hG N h5 P)
    have hP : Nat.card P = 5 := by
      simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1
    have hQ : Nat.card Q = 5 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (sylow_five_le_of_normal_of_five_dvd hG N h5 P)).toEquiv).trans hP
    have hle : 36 ≤ Nat.card (Sylow 5 N) := by
      rw [← hS]
      exact Nat.card_le_card_of_injective (fun T : Sylow 5 G => T.subtype
        (sylow_five_le_of_normal_of_five_dvd hG N h5 T)) (fun _ _ => Sylow.subtype_injective)
    have hcount := Nat.le_of_dvd (Nat.pos_of_ne_zero (Q : Subgroup N).index_ne_zero_of_finite) Q.card_dvd_index
    have hlarge : 180 ≤ Nat.card N := by rw [← Q.card_mul_index, hQ]; omega
    have hsmall : Nat.card N ≤ 180 := by
      have hindex : 2 ≤ N.index := Nat.le_of_lt_succ ?_
      · have hm := Nat.mul_le_mul_left (Nat.card N) hindex
        rw [N.card_mul_index, hG] at hm
        omega
      · have hn0 : N.index ≠ 0 := N.index_ne_zero_of_finite
        have hn1 : N.index ≠ 1 := fun h => hnt (Subgroup.index_eq_one.mp h)
        omega
    have hcard : Nat.card N = 180 := le_antisymm hsmall hlarge
    have hindex : Q.index = 36 := by
      have heq := Q.card_mul_index
      rw [hQ, hcard] at heq
      omega
    exact card_sylow_five_ne_thirty_six_of_card_one_hundred_eighty hcard
      (by omega)
  · exact Or.inl (hrad N hN (isSolvable_of_card_dvd_seventy_two
      (dvd_seventy_two_of_dvd_three_hundred_sixty (hG ▸ N.card_subgroup_dvd_card) h5)))

/-- Every group of order 360 is simple or has a nontrivial solvable normal subgroup. -/
theorem order_three_hundred_sixty_simple_or_normal_solvable {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 360) :
    IsSimpleGroup G ∨ ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N := by
  by_cases hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N
  · exact Or.inr hex
  left
  have hrad (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
    by_contra h
    exact hex ⟨N, hn, h, hs⟩
  rcases order_three_hundred_sixty_sylow_five_cases hG with h | h | h
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let P : Sylow 5 G := default
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hbot := hrad P P.normal_of_subsingleton inferInstance
    have hP : Nat.card P = 5 := by
      simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1
    rw [hbot, Subgroup.card_bot] at hP
    contradiction
  · exact isSimpleGroup_of_card_sylow_five_eq_six hG h hrad
  · exact no_proper_normal_of_card_sylow_five_eq_thirty_six hG h hrad

end Erdos1160

/-- info: 'Erdos1160.order_three_hundred_sixty_simple_or_normal_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_sixty_simple_or_normal_solvable
