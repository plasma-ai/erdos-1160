module

public import Erdos1160.PairedInvolutions

import Erdos1160.ClassSquareCentralizerBound
import all Erdos1160.PrimeClassSquareCoefficient

/-!
# Involutions when a prime-order Sylow subgroup has twice its order as normalizer

Every involution class contains an inverter. Conjugating by the Sylow
subgroup gives a single class. The class square bound then restricts
the centralizer order of a central involution in a Sylow two-subgroup.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

private theorem strict_paired_bound {n p c d : ℕ} {b : ℤ} (hn : 0 < n) (hd : 2 ≤ d)
    (hlo : -(d : ℤ) < b) (hhi : b < d)
    (heq : (n : ℤ) * (d - b) ^ 2 = (p : ℤ) * c ^ 2 * d * (d + 1)) :
    p * c ^ 2 < 4 * n := by
  have hsq : ((d : ℤ) - b) ^ 2 < 4 * d * (d + 1) := by
    nlinarith [mul_pos (show 0 < (d : ℤ) + b by omega) (show 0 < 3 * (d : ℤ) - b by omega)]
  have hlt := mul_lt_mul_of_pos_left hsq (show 0 < (n : ℤ) by omega)
  rw [heq] at hlt
  have h : (p : ℤ) * c ^ 2 < 4 * n := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (d : ℤ) * (d + 1) by positivity)
    linarith only [hlt]
  exact_mod_cast h

/-- The class square and the strict trace bound constrain the same centralizer. -/
theorem paired_class_of_bound {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {p n m : ℕ} [Fact p.Prime] (hp : 2 < p) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : Nat.card P = p) (hN : Nat.card (normalizer (P : Set G)) = 2 * p)
    (htwo : ∀ T : Sylow 2 G, Nat.card T = m)
    (hm : 1 < m)
    (hcheck : ∀ c : ℕ, c ∣ n → m ∣ c → c ^ 2 ≤ n → p * c ^ 2 < 4 * n → c = m) :
    ∃ z : G, orderOf z = 2 ∧ Nat.card (centralizer ({z} : Set G)) = m ∧
      ∀ t : G, orderOf t = 2 → IsConj z t := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx, he, hcoeff⟩ := paired_involutions hp hns P hP hN
  have hrev (t : G) (ht : orderOf t = 2) :
      ∃ u : G, IsConj u t ∧ u⁻¹ = u ∧ MulAut.conj u x = x⁻¹ := by
    have hn := (hcoeff t ht).1.trans_ne (by omega : p ≠ 0)
    rw [MonoidAlgebra.classMulCoeff_eq (z := x) ConjClasses.mem_carrier_mk] at hn
    obtain ⟨⟨⟨a, b⟩, ha, hb, hab⟩⟩ := (Nat.card_ne_zero.mp hn).1
    change a * b = x at hab
    have ha' := inverse_of_class_involution t ht ha
    have hb' := inverse_of_class_involution t ht hb
    have haa : a * a = 1 := by simpa only [ha'] using inv_mul_cancel a
    refine ⟨a, ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp ha), ha', ?_⟩
    change a * x * a⁻¹ = x⁻¹
    rw [← hab, mul_inv_rev, ha', hb', ← mul_assoc a a, haa, one_mul]
  let T : Sylow 2 G := default
  have hT := htwo T
  obtain ⟨z, hz, hle⟩ := exists_central_involution T (by rwa [hT])
  refine ⟨z, hz, ?_, ?_⟩
  · have hb := centralizer_sq_le_of_class_mul_coeff x z (by
      rw [(hcoeff z hz).1, he, Nat.card_zpowers, hx])
    have hd := card_dvd_of_le hle
    rw [hT] at hd
    have hc := (centralizer ({z} : Set G)).card_subgroup_dvd_card
    rw [hG] at hc hb
    obtain ⟨_, d, b, hmin, _, _, _, hlo, hhi, heq⟩ := hcoeff z hz
    rw [hG] at heq
    exact hcheck _ hc hd hb (strict_paired_bound (hG ▸ Nat.card_pos (α := G)) hmin hlo hhi heq)
  · intro t ht
    obtain ⟨u, hu, hi, hu'⟩ := hrev z hz
    obtain ⟨v, hv, _, hv'⟩ := hrev t ht
    have hm : v * u ∈ zpowers x := by
      rw [← he]
      apply mem_centralizer_singleton_iff.mpr
      apply mul_inv_eq_iff_eq_mul.mp
      change MulAut.conj (v * u) x = x
      rw [map_mul, MulAut.mul_apply, hu', map_inv, hv', inv_inv]
    have h := conjugate_reverser hp x u hx hu' (v * u) hm
    rw [mul_assoc, show u * u = 1 by simpa only [hi] using inv_mul_cancel u, mul_one] at h
    exact hu.symm.trans (h.trans hv)

theorem paired_involution_centralizers {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {p n : ℕ} [Fact p.Prime] (hp : 2 < p) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : Nat.card P = p) (hN : Nat.card (normalizer (P : Set G)) = 2 * p)
    (htwo : ∀ T : Sylow 2 G, Nat.card T = 64)
    (hcheck : ∀ c : ℕ, c ∣ n → 64 ∣ c → c ^ 2 ≤ n → c = 64) :
    ∃ z : G, orderOf z = 2 ∧ Nat.card (centralizer ({z} : Set G)) = 64 ∧
      ∀ t : G, orderOf t = 2 → IsConj z t := by
  exact paired_class_of_bound hp hG hns P hP hN htwo (by decide)
    (fun c hc hd hb _ => hcheck c hc hd hb)

end Erdos1160.CharacterRows
