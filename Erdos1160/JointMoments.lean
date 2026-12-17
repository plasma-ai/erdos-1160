module

public import Erdos1160.CentralMoments
public import Erdos1160.FullProjection
public import Erdos1160.JointSearch
public import Erdos1160.SmallDegree
import all Erdos1160.PrimeDegreeBasics

/-! # Comparing two involution columns when all nonidentity powers are conjugate -/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

local notation "R" => ZMod p

theorem joint_test {n t m : ℕ} (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G)
    (hp : 2 < p) (h₂ : 2 ∣ n) (hev : 2 ∣ t) (hpt : t = p - 1)
    (hall : ∀ Q : Sylow p G, Nat.card Q = p ∧ Nat.card (centralizer (Q : Set G)) = p ∧
      Nat.card (normalizer (Q : Set G)) = p * t)
    (y : G) (hy : orderOf y = 2) (hm : m ∣ Nat.card (centralizer ({y} : Set G))) :
    jointSearch n p t m (degreePairs (degreeTable n) p t) t 0 t (-1) [] = true := by
  classical
  let P : Sylow p G := default
  obtain ⟨hP, hC, hN⟩ := hall P
  obtain ⟨x, hxP, hx, U, hU, hone, hcard, hcent, hfus⟩ := prime_sylow_multipliers P hP
  obtain ⟨u, hu, hpu, hu₂, hut, hub, _, f, hf, hf₂, hftr, hlin, hsq⟩ :=
    inverter_moments hp hns P (fun Q => (hall Q).1) (fun Q => (hall Q).2.1)
      (by rw [hN]; exact dvd_mul_of_dvd_right hev p) x hxP hx hcent
  obtain ⟨b, hb, hpb, hbm, k, hk, hbt, _, g, hg, hg₂, hgtr, hlin', hsq'⟩ :=
    central_moments hp hns P (fun Q => (hall Q).1) (fun Q => (hall Q).2.1)
      x hxP hx y hy hm
  rw [hG] at hu hu₂ hut hub hf₂ hsq hb hbm hbt hg₂ hsq'
  rw [hN, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos] at hut hbt
  let T (χ : Irr G) (a : R) := χ (x ^ a.val)
  have hpow : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
  choose m hm using fun χ : Irr G => exists_trace_restriction χ x hpow
  have hdegree (χ : Irr G) : χ.degreeNat = ∑ j, m χ j := by
    have h := hm χ 0
    simp only [ZMod.val_zero, pow_zero, phase_zero_right, mul_one, Irr.degreeNat_spec] at h
    exact_mod_cast h
  have hcol (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∑ χ, T χ a * starRingEnd ℂ (T χ b) =
        ∑ v ∈ U, if a = v * b then (p : ℂ) else 0 := by
    have h := Irr.second_orthogonality (x ^ a.val) (x ^ b.val)
    rw [hcent a ha, hC] at h
    have he : IsConj (x ^ a.val) (x ^ b.val) ↔ ∃ v ∈ U, a = v * b :=
      isConj_comm.trans (hfus b a hb ha)
    simp only [he] at h
    exact h.trans (column_sum U hb)
  have hid (a : R) (ha : a ≠ 0) : ∑ χ, (χ.degreeNat : ℂ) * T χ a = 0 := by
    have hne : x ^ a.val ≠ 1 := by
      intro h
      have hd := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [hx] at hd
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_zero_iff a.val p).2 hd
    have hc : ¬ IsConj (x ^ a.val) 1 := fun h => hne (isConj_one_left.mp h)
    have h := Irr.second_orthogonality (x ^ a.val) 1
    simp only [ite_eq_right hc, Irr.degreeNat_spec, map_natCast] at h
    simpa only [T, mul_comm] using h
  have ht : U.card = t := by
    obtain ⟨he, _, _⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
    rw [hC, hN, ← hcard] at he
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos he
  let : Nonempty (Irr G) := ⟨Irr.one⟩
  obtain ⟨v, hve, hv, hmod, hw⟩ := full_projection U hU hone T m Irr.degreeNat
    Irr.degreeNat_pos hm hcol hid Irr.one (fun _ => Irr.one_apply _) (ht.trans hpt)
  have h₁ := ColumnFits.support (n := n) (u := u) (k := p) v Irr.degreeNat f Irr.one
    degree_one hve hf hf₂ hftr (hw f 0 (by simpa only [Int.cast_zero, T] using hlin))
    (hw _ _ (by simpa only [Int.cast_natCast, T] using hsq))
  have h₂' := ColumnFits.support (n := n) (u := b) (k := k) v Irr.degreeNat g Irr.one
    degree_one hve hg hg₂ hgtr (hw g 0 (by simpa only [Int.cast_zero, T] using hlin'))
    (hw _ _ (by simpa only [Int.cast_natCast, T] using hsq'))
  let S := (univ.erase (Irr.one : Irr G)).filter fun i => v i ≠ 0
  have hs (F : Irr G → ℤ) : ∑ z ∈ S, F z * v z = (∑ z, F z * v z) - F Irr.one := by
    have h : ∑ z ∈ S, F z * v z = ∑ z ∈ univ.erase Irr.one, F z * v z :=
      sum_subset (filter_subset _ _) fun z hz h => by
        rw [show v z = 0 by simpa [S, hz] using h, mul_zero]
    rw [h, sum_erase_eq_sub (mem_univ Irr.one), hve, mul_one]
  have hnorm : ∑ z ∈ S, v z ^ 2 = (t : ℤ) := by
    simp only [sq] at hv ⊢
    rw [hs v, hv, hve]
    omega
  have hsum : ∑ z ∈ S, (z.degreeNat : ℤ) * v z = -1 := by
    rw [hs (fun z => z.degreeNat), hw (fun z => z.degreeNat) 0, degree_one]
    · norm_num
    · simpa only [Int.cast_natCast, Int.cast_zero] using hid
  conv_lhs => arg 8; rw [← hnorm]
  rw [← hsum]
  refine jointSearch_of_support v Irr.degreeNat f g hu hpu hu₂ hut hub hb hpb hbm hk hbt S
    ?_ (fun z hz => (mem_filter.mp hz).2) t 0 (fun _ _ => Nat.zero_le _) hnorm.le h₁ h₂'
  intro z hz
  have hle := (single_le_sum (fun i _ => sq_nonneg (v i)) hz).trans_eq hnorm
  obtain ⟨hz', hnz⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_coefficientRange hle,
    degree_mem hG h₂ hns z (mem_erase.mp hz').1⟩, hnz, ?_⟩
  rw [hdegree]
  exact hmod z

end Erdos1160.CharacterRows
