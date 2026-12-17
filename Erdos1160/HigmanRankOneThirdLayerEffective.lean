module

public import Erdos1160.HigmanJacobiRawEffective
public import Erdos1160.HigmanRankOneIntrinsicCount

import Mathlib.Algebra.Group.Nat.Even
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open scoped commutatorElement

namespace Erdos1160.Higman

private theorem two_mul_triangular (d : ℕ) : 2 * (d * (d + 1) / 2) = d * (d + 1) := by
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self d
  omega

private theorem mul_triangular_div (a d : ℕ) :
    a * d * (d + 1) / 2 = a * (d * (d + 1) / 2) := by
  rw [Nat.mul_assoc]
  exact Nat.mul_div_assoc a (even_iff_two_dvd.mp (Nat.even_mul_succ_self d))

private theorem rank_one_exponent_le_raw {d k : ℕ} (hk : 1 ≤ k) :
    k + ((k + 1) * d * (d + 1) / 2 - 2 * (d - 1).choose 2) ≤
      (k + 1) * (d * (d + 1) / 2) + 2 * k + 1 - 2 * (d - 1).choose 2 := by
  rw [mul_triangular_div]
  have hB : 2 * (d - 1).choose 2 ≤ d * (d + 1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  have hBA := hB.trans ((two_mul_triangular d).symm.trans_le (Nat.mul_le_mul_right _ (show 2 ≤ k + 1 by omega)))
  omega

private theorem gWith_rankOne_profiles_le_effective (P : FiniteGrp.{0} → Prop)
    (n : ℕ) (hn : 256 ≤ n)
    (hRank : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      2 ≤ Group.rank G ∧ Group.rank G + 2 ≤ n)
    (hFixed : ∀ (d : ℕ) {k : ℕ}, 1 ≤ k →
      gWith (fun G => Group.rank G = d + 1 ∧ P G) (2 ^ ((k + 1) + (d + 1))) ≤
        (d + 1) * 2 ^ k * 2 ^ ((k + 1) * (d + 1) * (d + 2) / 2 - 2 * d.choose 2)) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // 2 ≤ d.val ∧ d.val + 2 ≤ n}
  let : Fintype I := Fintype.ofFinite I
  let Q (i : I) (G : FiniteGrp.{0}) := Group.rank G = i.val.val ∧ P G
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  have htotal : gWith P (2 ^ n) ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
    apply gWith_le_sum_of_order_cover Q
    intro G hG hP
    obtain ⟨hd, hs⟩ := hRank G hG hP
    exact ⟨⟨⟨Group.rank G, by omega⟩, hd, hs⟩, rfl, hP⟩
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let B := (2 : ℝ) ^ A
  have hcount (i : I) : (gWith (Q i) (2 ^ n) : ℝ) ≤ ((n : ℝ) + 1) * B := by
    let d := i.val.val
    let k := n - d - 1
    let E := (k + 1) * d * (d + 1) / 2 - 2 * (d - 1).choose 2
    have hd := i.property.1
    have hs := i.property.2
    have hpred : d - 1 + 1 = d := by omega
    have hpred' : d - 1 + 2 = d + 1 := by omega
    have hk : 1 ≤ k := by dsimp [k, d]; omega
    have hdk : d + k + 1 = n := by dsimp [k, d]; omega
    have hcarg : (k + 1) + d = n := by omega
    have hx := raw_rank_one_exponent_le_effective hn hd hdk
    have hc := hFixed (d - 1) (k := k) hk
    rw [hpred, hpred', hcarg] at hc
    calc
      _ ≤ ((d * 2 ^ k * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (d : ℝ) * (2 : ℝ) ^ ((k + E : ℕ) : ℝ) := by
        push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_assoc, ← pow_add, Real.rpow_natCast]
      _ ≤ ((n : ℝ) + 1) * B := by
        have hdn : d ≤ n + 1 := by omega
        have hEA : ((k + E : ℕ) : ℝ) ≤ A := by
          have hraw := rank_one_exponent_le_raw (d := d) hk
          have hraw' : ((k + E : ℕ) : ℝ) ≤
              ↑((k + 1) * (d * (d + 1) / 2) + 2 * k + 1 - 2 * (d - 1).choose 2 : ℕ) := by
            exact_mod_cast hraw
          dsimp [A]
          linarith only [hraw', hx]
        exact mul_le_mul (by exact_mod_cast hdn)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA) (by positivity) (by positivity)
  calc
    _ ≤ ∑ i : I, (gWith (Q i) (2 ^ n) : ℝ) := by exact_mod_cast htotal
    _ ≤ ∑ _i : I, ((n : ℝ) + 1) * B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Fintype.card I : ℝ) * (((n : ℝ) + 1) * B) := by simp [nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ 2) * B := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ ≤ (2 : ℝ) ^ (n * 2 : ℕ) * B := by
      rw [pow_mul]
      have hn' : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
      gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [A, B]
      push_cast
      ring

private theorem commute_of_rank_le_one {G : Type*} [Group G] [Finite G]
    (hRank : Group.rank G ≤ 1) (x y : G) : Commute x y := by
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (hS.trans_le hRank)
  have hz : Subgroup.zpowers a = ⊤ := by
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro b hb
    have hba := Finset.mem_singleton.mp (ha hb)
    rw [hba]
    exact Subgroup.mem_zpowers a
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, hz⟩
  let : CommGroup G := IsCyclic.commGroup
  exact Commute.all x y

private theorem rank_two_le_of_rankOneThirdLayerPairing {G : FiniteGrp.{0}}
    (hP : HasRankOneThirdLayerPairing G) : 2 ≤ Group.rank G := by
  by_contra! hRank
  obtain ⟨e, c, hc, hr⟩ := hP
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hzero : c = 0 := by
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro v
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) (Additive.toMul w)
    obtain ⟨⟨x, hxTop⟩, hx⟩ := QuotientGroup.mk'_surjective
      (R.subgroupOf (⊤ : Subgroup G)) (Additive.toMul v)
    have hyw : Additive.ofMul ((QuotientGroup.mk' (K.subgroupOf R)) y) = w :=
      congrArg Additive.ofMul hy
    have hxv : Additive.ofMul ((QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)))
        ⟨x, Subgroup.mem_top x⟩) = v := congrArg Additive.ofMul hx
    have hcomm := (commute_of_rank_le_one (Nat.le_of_lt_succ hRank) (y : G) x).commutator_eq
    have h := hc y x
    dsimp only at h
    rw [hyw, hxv, hcomm] at h
    have he : e.symm (Multiplicative.ofAdd (c w v)) = 1 := Subtype.ext h
    have hz := congrArg (fun q : K => (e q).toAdd) he
    change c w v = 0
    simpa only [MulEquiv.apply_symm_apply, map_one, toAdd_ofAdd, toAdd_one] using hz
  have hf : c.flip = 0 := hzero ▸ rfl
  rw [hf, LinearMap.range_zero, finrank_bot] at hr
  exact Nat.zero_ne_one hr

private theorem rank_bounds_of_rankOneThirdLayerPairing {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (hP : HasRankOneThirdLayerPairing G) :
    2 ≤ Group.rank G ∧ Group.rank G + 2 ≤ n := by
  have hd := rank_two_le_of_rankOneThirdLayerPairing hP
  obtain ⟨e, c, hc, hr⟩ := hP
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let W := ExponentTwoLayerSpace R
  let k := Module.finrank (ZMod 2) W
  let : Finite W := finite_exponentTwoLayerSpace R
  let : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  have hk : 1 ≤ k := by
    by_contra! h
    have h0 : Module.finrank (ZMod 2) W = 0 := show k = 0 by omega
    let : Subsingleton W := Module.finrank_zero_iff.mp h0
    have hzero : c = 0 := by
      apply LinearMap.ext
      intro w
      rw [Subsingleton.elim w 0, map_zero]
      rfl
    have hf : c.flip = 0 := hzero ▸ rfl
    rw [hf, LinearMap.range_zero, finrank_bot] at hr
    exact Nat.zero_ne_one hr
  have hP3 : Nat.card K = 2 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
  have hrel : K.relIndex R = 2 ^ k := exponentTwoLayer_relIndex R
  have hR : Nat.card R = 2 ^ (k + 1) := by
    have h := K.relIndex_mul_card R
    rw [inf_eq_left.mpr (exponentTwoLayer_le R), hrel, hP3, ← pow_succ] at h
    exact h.symm
  have hidx : R.index = 2 ^ Group.rank G := index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hsum : k + 1 + Group.rank G = n := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    have h := R.card_mul_index
    rw [hR, hidx, hG, ← pow_add] at h
    exact h
  exact ⟨hd, by omega⟩

/-- The entire rank-one part of the noncentral third-layer profile fits the effective
exponent with ten bits available for combining cases. -/
theorem gWith_rankOneThirdLayerPairing_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasRankOneThirdLayerPairing (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) :=
  gWith_rankOne_profiles_le_effective HasRankOneThirdLayerPairing n hn
    (fun _ => rank_bounds_of_rankOneThirdLayerPairing) gWith_rankOneThirdLayerPairing_le

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankOneThirdLayerPairing_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankOneThirdLayerPairing_le_effective
