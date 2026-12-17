module

public import Erdos1160.FivePrimeFactorSimpleCensus

import all Erdos1160.FourPrimeFactorSimpleOrders
import Erdos1160.HigmanClassTwoEffective
import Erdos1160.Order3444Solvable
import Erdos1160.OrderSixty
import Erdos1160.SelfCentralizingOddHall
import Erdos1160.SimpleSylowAutomorphismOrder
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Nonsolvable class counts at orders with at most five prime factors -/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

private theorem primeFactorsList_length_pos_of_one_lt {n : ℕ} (hn : 1 < n) :
    0 < n.primeFactorsList.length := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  rw [List.length_eq_zero_iff.mp h, List.prod_nil] at he
  omega

private theorem prime_not_dvd_one_hundred_twenty {p : ℕ} (hp : p.Prime) (h : 12 < p) : ¬ p ∣ 120 := by
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 12 * 10 from hd) with hd | hd
  · have := Nat.le_of_dvd (by decide : 0 < 12) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 10) hd
    omega

private theorem has_normal_prime_of_normal_nonsolvable_sixty {G : FiniteGrp.{0}}
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 60) (hns : ¬ Group.IsSolvable N)
    {p : ℕ} (hp : p.Prime) (hlarge : 12 < p) (hindex : N.index = p) : HasNormalPrime p G := by
  obtain ⟨e⟩ := alternating_five_of_nonsolvable_of_factor_length_le_four (FiniteGrp.of N) hns
    (by change (Nat.card N).primeFactorsList.length ≤ 4; rw [hN]; decide +kernel)
  let : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  let : IsSimpleGroup N := e.isSimpleGroup
  have haut : Nat.card (MulAut N) ∣ 120 :=
    card_mulAut_dvd_of_prime_successor_test (p := 5) (k := 12) Nat.prime_five hN
      (by decide) (by decide) (by decide +kernel)
  have hcop : p.Coprime 120 := hp.coprime_iff_not_dvd.mpr (prime_not_dvd_one_hundred_twenty hp hlarge)
  obtain ⟨P, hP⟩ := Subgroup.exists_right_complement'_of_coprime
    (N := N) (by rw [hN, hindex]; exact hcop.symm.of_dvd_left (by decide : 60 ∣ 120))
  have hcard : Nat.card P = p := hP.symm.index_eq_card.symm.trans hindex
  let f : P →* MulAut N := (MulAut.conjNormal (H := N)).comp P.subtype
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  have hf (x : P) : f x = 1 := by
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes hcop
      ((orderOf_map_dvd f x).trans (hcard ▸ orderOf_dvd_natCard x))
      ((orderOf_dvd_natCard (f x)).trans haut)
  have hcent : P ≤ centralizer (N : Set G) := by
    intro x hx
    rw [← conjNormal_ker_eq_centralizer N]
    exact hf ⟨x, hx⟩
  have hn : N ≤ normalizer (P : Set G) :=
    (le_centralizer_iff.mp hcent).trans (centralizer_le_normalizer (P : Set G))
  exact ⟨P, normalizer_eq_top_iff.mp (top_unique (hP.sup_eq_top ▸ sup_le hn le_normalizer)), hcard⟩

private theorem nonsolvable_five_factor_large_has_normal_prime {G : FiniteGrp.{0}}
    (hlarge : 2048 < Nat.card G) (hns : ¬ Group.IsSolvable G)
    (hΩ : (Nat.card G).primeFactorsList.length ≤ 5) :
    ∃ p, p.Prime ∧ 12 < p ∧ Nat.card G = p * 60 ∧ HasNormalPrime p G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hproper : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra h
    let : IsSimpleGroup G := ⟨fun N hN => by
      by_contra! hh
      exact h ⟨N, hN, hh.1, hh.2⟩⟩
    have hfive : (Nat.card G).primeFactorsList.length = 5 := by
      by_contra! hh
      have he := card_eq_sixty_of_nonsolvable_of_factor_length_le_four G hns (by omega)
      omega
    have hmem := mem_fiveFactorSimpleCandidates_of_simple G hns hfive
    simp only [fiveFactorSimpleCandidates, Finset.mem_insert, Finset.mem_singleton] at hmem
    have he : Nat.card G = 3444 := by omega
    exact hns (isSolvable_of_card_dvd_order3444 G (he ▸ dvd_rfl))
  obtain ⟨N, hnormal, hbot, htop⟩ := hproper
  let : N.Normal := hnormal
  let A := FiniteGrp.of N
  let B := FiniteGrp.of (G ⧸ N)
  have hA : 1 < Nat.card A := N.one_lt_card_iff_ne_bot.mpr hbot
  have hB : 1 < Nat.card B := N.index_eq_card ▸ N.one_lt_index_of_ne_top htop
  have hcard : Nat.card A * Nat.card B = Nat.card G := by
    change Nat.card N * Nat.card (G ⧸ N) = Nat.card G
    rw [← N.index_eq_card, N.card_mul_index]
  have hlen := (Nat.perm_primeFactorsList_mul (by omega : Nat.card A ≠ 0)
    (by omega : Nat.card B ≠ 0)).length_eq
  rw [hcard, List.length_append] at hlen
  have hApos := primeFactorsList_length_pos_of_one_lt hA
  have hBpos := primeFactorsList_length_pos_of_one_lt hB
  by_cases hAs : Group.IsSolvable A
  · have hBs : ¬ Group.IsSolvable B := by
      intro hBs
      let : Group.IsSolvable N := hAs
      let : Group.IsSolvable (G ⧸ N) := hBs
      exact hns (Group.isSolvable_of_subgroup_quotient N)
    have he := card_eq_sixty_of_nonsolvable_of_factor_length_le_four B hBs (by omega)
    have hh : (Nat.card B).primeFactorsList.length = 4 := by rw [he]; decide +kernel
    have hp := (one_or_prime_of_factor_length_le_one (by omega : 0 < Nat.card A)
      (by omega)).resolve_left (by omega)
    rw [he] at hcard
    exact ⟨Nat.card A, hp, by omega, hcard.symm, N, hnormal, rfl⟩
  · have he := card_eq_sixty_of_nonsolvable_of_factor_length_le_four A hAs (by omega)
    have hh : (Nat.card A).primeFactorsList.length = 4 := by rw [he]; decide +kernel
    have hp := (one_or_prime_of_factor_length_le_one (by omega : 0 < Nat.card B)
      (by omega)).resolve_left (by omega)
    rw [he, mul_comm] at hcard
    have hb : 12 < Nat.card B := by omega
    exact ⟨Nat.card B, hp, hb, hcard.symm,
      has_normal_prime_of_normal_nonsolvable_sixty N he hAs hp hb N.index_eq_card⟩

/-- Above order 2048, the only nonsolvable contribution at five factors has
a normal prime-order subgroup and quotient of order sixty. -/
theorem gWith_nonsolvable_le_of_primeFactorsList_length_le_five {n : ℕ} (hn : 2048 < n)
    (hΩ : n.primeFactorsList.length ≤ 5) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ 1740 := by
  classical
  let X := classesWith (fun G => ¬ Group.IsSolvable G) n
  by_cases hex : X.Nonempty
  · obtain ⟨_, G, ⟨hG, hns⟩, _⟩ := hex
    obtain ⟨p, hp, hlarge, he, _⟩ :=
      nonsolvable_five_factor_large_has_normal_prime (hG.symm ▸ hn) hns (hG.symm ▸ hΩ)
    have he' : n = p * 60 := hG.symm.trans he
    have hsub : X ⊆ classesWith (HasNormalPrime p) n := by
      rintro _ ⟨H, ⟨hH, hHns⟩, rfl⟩
      obtain ⟨q, _, _, hq, hnormal⟩ :=
        nonsolvable_five_factor_large_has_normal_prime (hH.symm ▸ hn) hHns (hH.symm ▸ hΩ)
      have heq : q = p := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 60)
        (hq.symm.trans (hH.trans he'))
      exact ⟨H, ⟨hH, heq ▸ hnormal⟩, rfl⟩
    let : Fact p.Prime := ⟨hp⟩
    have hcop : p.Coprime 60 :=
      (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_one_hundred_twenty hp hlarge)).of_dvd_right
        (by decide : 60 ∣ 120)
    calc
      _ ≤ gWith (HasNormalPrime p) n := Set.ncard_le_ncard hsub (classesWith_finite _ _)
      _ ≤ 60 * g 60 := he'.symm ▸ normal_prime_classes_le p 60 hcop
      _ ≤ 1740 := Nat.mul_le_mul_left _ g_sixty_le_twenty_nine
  · change X.ncard ≤ 1740
    rw [Set.not_nonempty_iff_eq_empty.mp hex, Set.ncard_empty]
    decide

/-- The nonsolvable count uses at most half of the dyadic count throughout
the range beyond the verified eleven-exponent prefix. -/
theorem two_mul_nonsolvable_le_g_two_pow_of_primeFactorsList_length_le_five {n m : ℕ}
    (hn : 2 ^ 11 < n) (hm : 12 ≤ m) (hΩ : n.primeFactorsList.length ≤ 5) :
    2 * gWith (fun G => ¬ Group.IsSolvable G) n ≤ g (2 ^ m) := by
  calc
    _ ≤ 2 * 1740 := Nat.mul_le_mul_left _ (gWith_nonsolvable_le_of_primeFactorsList_length_le_five hn hΩ)
    _ ≤ Higman.higmanLowerBoundEval 12 := by decide +kernel
    _ ≤ g (2 ^ 12) := Higman.higmanLowerBoundEval_le 12
    _ ≤ g (2 ^ m) := g_pow_mono hm

end Erdos1160

/-- info: 'Erdos1160.two_mul_nonsolvable_le_g_two_pow_of_primeFactorsList_length_le_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_mul_nonsolvable_le_g_two_pow_of_primeFactorsList_length_le_five
