module

public import Erdos1160.ProductSocleCensusArithmetic
public import Erdos1160.RadicalFreeProductSocleProfile

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalSylowTwoNilpotentComplementTail
import Erdos1160.SolvableRadical
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting radical-free groups from the census of their simple factors
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A bound on the number of simple types at each order, together with
the outer automorphism bound for each type, controls the number of groups
having socle factors from those types. -/
theorem gWith_le_of_simple_socle_type_census {n : ℕ} (hn1 : 1 < n)
    {P A : FiniteGrp.{0} → Prop}
    (hSimple : ∀ H, A H → IsSimpleGroup H)
    (hNonabelian : ∀ H, A H → ¬ IsMulCommutative H)
    (hOuter : ∀ H, A H → Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith A d ≤ d ^ (2 * d.primeFactorsList.length - 4))
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G →
      ∃ (k : ℕ) (s : Fin k → ℕ), 0 < k ∧ (∀ i, 0 < s i ∧ s i ≤ n) ∧
        (∏ i, s i) ∣ n ∧ HasProductSocleProfile A s G) :
    gWith P n ≤ n ^ (2 * n.primeFactorsList.length) := by
  classical
  have hn : 0 < n := by omega
  let w := n.primeFactorsList.length
  have hwpos : 0 < w := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil n).mpr hn1)
  let I := Σ j : Fin w, Fin (j.val + 1) → Fin n
  let size (i : I) (j : Fin (i.1.val + 1)) : ℕ := (i.2 j).val + 1
  let valid (i : I) : Prop :=
    (∏ j, size i j) ∣ n ∧ ∀ j, 2 ≤ (size i j).primeFactorsList.length
  let R (i : I) (G : FiniteGrp.{0}) := valid i ∧ HasProductSocleProfile A (size i) G
  have hSize (H : FiniteGrp.{0}) (hA : A H) : 4 ≤ Nat.card H := by
    have hlen := two_le_primeFactorsList_length_of_nonabelian H (hNonabelian H hA)
    exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hlen).trans
      (two_pow_primeFactorsList_length_le (Nat.card_pos (α := H)).ne')
  have hsum : gWith P n ≤ ∑ i : I, gWith (R i) n := by
    apply Higman.gWith_le_sum_of_order_cover R
    intro G hG hP
    obtain ⟨k, s, hk, hs, hd, hprofile⟩ := hcover G hG hP
    have hfactor (i : Fin k) : 2 ≤ (s i).primeFactorsList.length := by
      obtain ⟨F, hF, _⟩ := hprofile
      rw [← (hF i).1]
      exact two_le_primeFactorsList_length_of_nonabelian (F i) (hNonabelian _ (hF i).2)
    have hlength : (∑ i, (s i).primeFactorsList.length) ≤ w := by
      have he := primeFactorsList_length_eq_sum_add_quotient_of_prod_dvd hn s (fun i => (hs i).1) hd
      rw [show w = n.primeFactorsList.length from rfl, he]
      exact Nat.le_add_right _ _
    have hcount : k ≤ ∑ i, (s i).primeFactorsList.length := by
      calc
        k = ∑ _ : Fin k, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => (by decide : 1 ≤ 2).trans (hfactor i)
    have hkw : k ≤ w := hcount.trans hlength
    cases k with
    | zero => omega
    | succ k =>
      let j : Fin w := ⟨k, by omega⟩
      let t (a : Fin (j.val + 1)) : Fin n := ⟨s a - 1, by
        have h := hs a
        omega⟩
      let i : I := ⟨j, t⟩
      have hi : size i = s := by
        funext a
        change s a - 1 + 1 = s a
        have h := (hs a).1
        omega
      refine ⟨i, ?_⟩
      change ((∏ a, size i a) ∣ n ∧ ∀ a, 2 ≤ (size i a).primeFactorsList.length) ∧
        HasProductSocleProfile A (size i) G
      rw [hi]
      exact ⟨⟨hd, hfactor⟩, hprofile⟩
  have hterm (i : I) : gWith (R i) n ≤ n ^ (2 * w - 2 * (i.1.val + 1)) := by
    by_cases hi : valid i
    · have hpos (j : Fin (i.1.val + 1)) : 0 < size i j := Nat.succ_pos _
      have hprofile : gWith (R i) n ≤ gWith (HasProductSocleProfile A (size i)) n :=
        Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
      exact hprofile.trans ((gWith_product_socle_profile_le A hSimple hNonabelian hOuter hSize (size i) hn
        hi.1).trans (product_socle_bound_le_of_simple_census A (size i) hn hpos hi.1 hi.2 hCensus))
    · have hzero : gWith (R i) n = 0 := by
        change (classesWith (R i) n).ncard = 0
        rw [Set.ncard_eq_zero (classesWith_finite _ _)]
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G, ⟨_, h⟩, _⟩
        exact hi h.1
      simpa only [hzero] using Nat.zero_le (n ^ (2 * w - 2 * (i.1.val + 1)))
  have hrow (j : Fin w) :
      (∑ s : Fin (j.val + 1) → Fin n, gWith (R ⟨j, s⟩) n) ≤ n ^ (2 * w - 1) := by
    let k := j.val + 1
    have hk : k ≤ w := Nat.succ_le_of_lt j.isLt
    have hkpos : 0 < k := Nat.succ_pos _
    calc
      _ ≤ ∑ _ : (Fin (j.val + 1) → Fin n), n ^ (2 * w - 2 * k) :=
        sum_le_sum fun s _ => hterm ⟨j, s⟩
      _ = n ^ k * n ^ (2 * w - 2 * k) := by
        simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_id, k]
      _ = n ^ (k + (2 * w - 2 * k)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hn (by omega)
  have hw : w ≤ n :=
    Nat.lt_two_pow_self.le.trans (two_pow_primeFactorsList_length_le hn.ne')
  calc
    _ ≤ ∑ i : I, gWith (R i) n := hsum
    _ = ∑ j : Fin w, ∑ s : Fin (j.val + 1) → Fin n, gWith (R ⟨j, s⟩) n := by
      change ∑ i : Sigma _, gWith (R i) n = _
      rw [← univ_sigma_univ, sum_sigma]
    _ ≤ ∑ _ : Fin w, n ^ (2 * w - 1) := sum_le_sum fun j _ => hrow j
    _ = w * n ^ (2 * w - 1) := by simp
    _ ≤ n * n ^ (2 * w - 1) := Nat.mul_le_mul_right _ hw
    _ = n ^ (2 * w) := by
      rw [← pow_succ', show 2 * w - 1 + 1 = 2 * w by omega]

/-- The census of nonabelian simple types bounds all radical-free groups of
a given order. -/
theorem gWith_radical_free_le_of_simple_type_census {n : ℕ} (hn : 1 < n)
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4)) :
    gWith (fun G => solvableRadical G = ⊥) n ≤ n ^ (2 * n.primeFactorsList.length) := by
  apply gWith_le_of_simple_socle_type_census hn
    (fun _ h => h.1) (fun _ h => h.2) (fun H h => hOuter H h.1 h.2) hCensus
  intro G hG hR
  have hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥ := by
    intro H hnormal hsolvable
    let : H.Normal := hnormal
    let : Group.IsSolvable H := hsolvable
    have h := le_solvableRadical H
    rw [hR] at h
    exact le_bot_iff.mp h
  obtain ⟨k, s, hzero, _, hs, hd, hprofile⟩ := exists_nonabelian_simple_socle_profile G hrad
  have hk : 0 < k := by
    by_contra! h
    have he := hzero.mp (by omega)
    omega
  exact ⟨k, s, hk, hG ▸ hs, hG ▸ hd, hprofile⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_radical_free_le_of_simple_type_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_free_le_of_simple_type_census
