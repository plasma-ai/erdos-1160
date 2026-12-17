module

public import Erdos1160.SevenColumn
import all Erdos1160.SevenColumn

/-! # Even centralizers of Sylow subgroups of order seven -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.CharacterRows

set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def forcedDegrees (t : ℕ) : Finset ℕ := if t = 2 then {15, 16} else {15, 32, 48}

theorem seven_degrees : ∀ n ∈ ({16800, 25200, 30240} : Finset ℕ),
    ∀ t ∈ ({2, 3} : Finset ℕ), ∀ b ∈ forcedDegrees t,
      characterSearch n 7 t 2 1 b = false := by
  decide +kernel

theorem even_seven_false {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {n t c : ℕ} (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G)
    (hn' : n ∈ ({16800, 25200, 30240} : Finset ℕ))
    (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hC' : Nat.card (centralizer (P : Set G)) = 7 * c)
    (hN : Nat.card (normalizer (P : Set G)) = 7 * c * t)
    (hc : 2 ∣ c) (ht' : t ∈ ({2, 3} : Finset ℕ)) : False := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn₀ : 2 ∣ n ∧ n ≤ 30240 := by
    simp only [mem_insert, mem_singleton] at hn'
    omega
  have ht₀ : t = 2 ∨ t = 3 := by simpa using ht'
  obtain ⟨a, b, ht, _, hsize, hC, v, s, h, D, E, hs, hve, hne, hk, hE, hn, hw,
    u, hu, f, hsum, _, htr, hres⟩ := prime_character_constraints hns P hP
  have he : b = c := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (hC.symm.trans hC')
  subst b
  have hcpos : 0 < 7 * c := hC ▸ Nat.card_pos
  have ha : a = t := Nat.eq_of_mul_eq_mul_left hcpos (hsize.symm.trans hN)
  subst a
  rw [hG] at hu hsum
  have hforce (b : ℕ) (hb : b ∈ forcedDegrees t) :
      ∃ z : Irr G, z ≠ Irr.one ∧ z.degreeNat = b ∧
        ¬ (7 : ℤ) ∣ (v z - if z ∈ E then t * s else 0) ∧
        (7 : ℤ) ∣ (b : ℤ) - (v z - if z ∈ E then t * s else 0) := by
    by_contra! hnone
    apply Bool.false_ne_true (seven_degrees n hn' t ht' b hb |>.symm.trans ?_)
    refine characterSearch_of_rows (by decide) ht Irr.degreeNat Irr.one degree_one
      (degree_mem hG hn₀.1 hns) (degree_sum hG) v s h D 1 E hs hve hne hk
      (.inr (one_dvd _)) hE hn hw ?_
    intro z hz
    by_cases hzero : (7 : ℤ) ∣ (v z - if z ∈ E then t * s else 0)
    · exact .inl hzero
    obtain ⟨hv, hge, _⟩ := (hres 0 (.inl rfl) z hz).resolve_left hzero
    refine .inr ⟨hv, .inr (hge.resolve_left (by omega)), fun he => ?_⟩
    exact hnone z hz he hzero (he ▸ hv)
  obtain ⟨x, hxe, hx, hxv, _⟩ := hforce 15 (by unfold forcedDegrees; split <;> simp)
  let d := if t = 2 then 16 else 32
  have hd : d = 16 ∨ d = 32 := by unfold d; split <;> simp
  obtain ⟨z, hze, hz, hzv, hzr⟩ := hforce d (by unfold d forcedDegrees; split <;> simp)
  have hcard : 0 < E.card := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h', zero_mul] at hk
    contradiction
  have hzE := exceptional_entry v Irr.one E s h (by omega : t ≤ 3) hs hve hne hcard
    (fun i hi => (hE i hi).2) hn z hze hd hzr
  have hD : D = d := (hE z hzE).1.symm.trans hz
  have hx' : x ∉ E := by
    intro hxE
    have := (hE x hxE).1
    omega
  have h15 := htr x hxe hc hxv
  rw [hx] at h15
  have htrace (i : Irr G) (hi : i ∈ E) : TraceAtInvolution 7 u d (f i) := by
    have hd' := (hE i hi).1.trans hD
    rw [← hd']
    apply htr i (fun he => hne (he ▸ hi)) hc
    simpa only [ite_eq_left hi, (hE i hi).2, Nat.cast_ofNat] using
      (show ¬ (7 : ℤ) ∣ h - t * s by
        rwa [ite_eq_left hzE, (hE z hzE).2] at hzv)
  have hu' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
  have hbound := hsum.trans (show (n : ℤ) ≤ 30240 by omega)
  rcases ht₀ with rfl | rfl
  · exact sixteen_column hu' f hbound E (by omega) x hx' h15 htrace
  obtain ⟨y, hye, hy, hyv, _⟩ := hforce 48 (by decide)
  have h48 := htr y hye hc hyv
  rw [hy] at h48
  have hy' : y ∉ E := by
    intro hyE
    have := (hE y hyE).1
    omega
  exact thirty_two_column hu' f hbound E (by omega) x y hx' hy'
    (by rintro rfl; omega) h15 h48 htrace

end Erdos1160.CharacterRows
