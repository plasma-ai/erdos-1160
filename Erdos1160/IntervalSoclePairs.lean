module

public import Erdos1160.IntervalSocleBound
public import Erdos1160.SocleProfileCount

import all Erdos1160.SingleSimpleSocleClassBudget
import all Erdos1160.Order1680RadicalFree
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OddThreeCoreSquareRemainder

/-!
# Radical-free groups with at most two simple socle factors

The product of the orders of the factors divides the group order. When no
product of three possible orders divides the group order, it suffices to
count the single factors and ordered pairs. The term at the full order
is the number of simple groups.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

namespace SoclePairs

/-- Ordered pairs of possible factors whose product divides the group order. -/
def pairs (S : Finset ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun u => u.1 * u.2 ∣ t

/-- Bound both automorphism groups by the images of generators and allow a swap. -/
def pairCost (t a b : ℕ) : ℕ :=
  intervalFactorCap a * intervalFactorCap b *
    (a ^ a.primeFactorsList.length * b ^ b.primeFactorsList.length * 2) ^
      (t / (a * b)).primeFactorsList.length

private abbrev Factor (H : FiniteGrp.{0}) := IsSimpleGroup H ∧ ¬ IsMulCommutative H

private def HasPair (u : ℕ × ℕ) := HasProductSocleProfile Factor ![u.1, u.2]

private theorem pair_le {t a b : ℕ} (ha : a ∈ intervalFactorOrders)
    (hb : b ∈ intervalFactorOrders) :
    gWith (HasPair (a, b)) t ≤ pairCost t a b := by
  let T (s : ℕ) := if s ∈ intervalFactorOrders then intervalFactorCap s else gWith Factor s
  have hc (s : ℕ) : gWith Factor s ≤ T s := by
    unfold T
    split
    · next h => exact (interval_factor_bounds h).2
    · exact le_rfl
  have h := gWith_product_socle_profile_le_tuple_cost_with (d := t) ![a, b] T hc
  have hTa : T a = intervalFactorCap a := ite_eq_left ha
  have hTb : T b = intervalFactorCap b := ite_eq_left hb
  simpa only [HasPair, pairCost, socleTupleCostWith, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hTa, hTb, Nat.factorial_two] using h

private def Single (S : Finset ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ s ∈ S, HasSimpleSocleOrder s G

private def Double (S : Finset ℕ) (t : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ u ∈ pairs S t, HasPair u G

private theorem single_le {S : Finset ℕ} (hs : S ⊆ intervalFactorOrders) (t : ℕ) :
    gWith (Single S) t ≤ ∑ s ∈ S, intervalFactorCap s *
      (intervalAutCap s / s) ^ (t / s).primeFactorsList.length := by
  classical
  have h : gWith (Single S) t ≤ ∑ x : S, gWith (HasSimpleSocleOrder x.val) t := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G _ ⟨s, hm, h⟩
    exact ⟨⟨s, hm⟩, h⟩
  rw [sum_coe_sort S (fun s => gWith (HasSimpleSocleOrder s) t)] at h
  refine h.trans (sum_le_sum fun s hm => ?_)
  obtain ⟨ha, hc⟩ := interval_factor_bounds (hs hm)
  exact (class_cost_of_single_simple_socle ha).trans (Nat.mul_le_mul_right _ hc)

private theorem double_le {S : Finset ℕ} (hs : S ⊆ intervalFactorOrders) (t : ℕ) :
    gWith (Double S t) t ≤ ∑ u ∈ pairs S t, pairCost t u.1 u.2 := by
  classical
  have h : gWith (Double S t) t ≤ ∑ u : pairs S t, gWith (HasPair u.val) t := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G _ ⟨u, hm, h⟩
    exact ⟨⟨u, hm⟩, h⟩
  rw [sum_coe_sort (pairs S t) (fun u => gWith (HasPair u) t)] at h
  refine h.trans (sum_le_sum fun u hm => ?_)
  obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hm).1
  exact pair_le (hs ha) (hs hb)

private theorem length_le_two {k n : ℕ} {S : Finset ℕ} {s : Fin k → ℕ}
    (hs : ∀ i, s i ∈ S) (hd : (∏ i, s i) ∣ n)
    (ht : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ a * b * c ∣ n) : k ≤ 2 := by
  by_contra! h
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hil : i ≠ l := by simp [i, l]
  have hjl : j ≠ l := by simp [j, l]
  have hprod := prod_dvd_prod_of_subset ({i, j, l} : Finset (Fin k)) univ s (subset_univ _)
  rw [prod_insert (by simp [hij, hil]), prod_pair hjl, ← mul_assoc] at hprod
  exact ht _ (hs i) _ (hs j) _ (hs l) (hprod.trans hd)

def cost (S : Finset ℕ) (t : ℕ) : ℕ :=
  (∑ s ∈ S, intervalFactorCap s * (intervalAutCap s / s) ^ (t / s).primeFactorsList.length) +
    ∑ u ∈ pairs S t, pairCost t u.1 u.2

theorem terminal_le {n t b : ℕ} {S : Finset ℕ} (ht : t ∣ n) (ht' : 1 < t) (hn : 0 < n)
    (hcover : ∀ s, s ∣ t → s ≠ n → SocleOrder s → s ∈ S)
    (hknown : S ⊆ intervalFactorOrders)
    (htriple : ∀ a ∈ insert n S, ∀ b ∈ insert n S, ∀ c ∈ insert n S, ¬ a * b * c ∣ n)
    (hb : t = n → SocleOrder n → gWith (fun G => IsSimpleGroup G) n ≤ b) :
    gWith (fun G => solvableRadical G = ⊥) t ≤ b + cost S t := by
  classical
  let Full (G : FiniteGrp.{0}) := t = n ∧ SocleOrder n ∧ IsSimpleGroup G
  have hf : gWith Full t ≤ b := by
    by_cases he : t = n ∧ SocleOrder n
    · obtain ⟨rfl, hs⟩ := he
      exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.2.2)).trans (hb rfl hs)
    · have h : classesWith Full t = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G, ⟨_, ht, hs, _⟩, rfl⟩
        exact he ⟨ht, hs⟩
      simp [gWith, h]
  have hrest : gWith (fun G => Single S G ∨ Double S t G) t ≤ cost S t :=
    (gWith_le_add_of_order_cover (fun _ _ h => h)).trans
      (Nat.add_le_add (single_le hknown t) (double_le hknown t))
  refine le_trans (gWith_le_add_of_order_cover ?_) (Nat.add_le_add hf hrest)
  intro G hG hr
  have hbot := order1680_no_solvable_normal_subgroup hr
  obtain ⟨k, s, hz, _, _, hd, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  rw [hG] at hd
  let : ∀ i, IsSimpleGroup (F i) := fun i => (hF i).2.1
  have hs (i : Fin k) : SocleOrder (s i) := by
    rw [← (hF i).1]
    exact socleOrder_of_simple (F i) fun h =>
      (hF i).2.2 ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  have hm (i : Fin k) (hne : s i ≠ n) : s i ∈ S :=
    hcover _ ((dvd_prod_of_mem s (mem_univ i)).trans hd) hne (hs i)
  have hlen := length_le_two (fun i => mem_insert.mpr (or_iff_not_imp_left.mpr (hm i)))
    (hd.trans ht) htriple
  have hk : k ≠ 0 := fun h => (by omega : Nat.card G ≠ 1) (hz.mp h)
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · let w := e.trans (MulEquiv.piUnique _)
    by_cases he : s 0 = n
    · have hcard : Nat.card (socle G) = n :=
        (Nat.card_congr w.toEquiv).trans ((hF 0).1.trans he)
      have htn := Nat.dvd_antisymm ht (he ▸ (dvd_prod_of_mem s (mem_univ 0)).trans hd)
      have htop := (socle G).eq_top_of_card_eq (hcard.trans (hG.trans htn).symm)
      have hi : IsSimpleGroup (socle G) := w.isSimpleGroup
      rw [htop] at hi
      let : IsSimpleGroup (⊤ : Subgroup G) := hi
      exact Or.inl ⟨htn, he ▸ hs 0, (Subgroup.topEquiv (G := G)).symm.isSimpleGroup⟩
    · exact Or.inr (Or.inl ⟨s 0, hm 0 he, F 0, (hF 0).1, (hF 0).2.1, (hF 0).2.2,
        hbot, ⟨w⟩⟩)
  · rw [Fin.prod_univ_two] at hd
    have hle := Nat.le_of_dvd hn (hd.trans ht)
    have hgt (i : Fin 2) : 1 < s i := (hF i).1 ▸ Finite.one_lt_card
    have h0 : s 0 < n :=
      lt_of_lt_of_le (lt_mul_of_one_lt_right (by have := hgt 0; omega) (hgt 1)) hle
    have h1 : s 1 < n :=
      lt_of_lt_of_le (lt_mul_of_one_lt_left (by have := hgt 1; omega) (hgt 0)) hle
    refine Or.inr (Or.inr ⟨(s 0, s 1), mem_filter.mpr
      ⟨mem_product.mpr ⟨hm 0 h0.ne, hm 1 h1.ne⟩, hd⟩, ?_⟩)
    have he : ![s 0, s 1] = s := by funext i; fin_cases i <;> rfl
    change HasProductSocleProfile Factor ![s 0, s 1] G
    rw [he]
    exact ⟨F, hF, hbot, ⟨e⟩⟩

end SoclePairs

end Erdos1160

/-- info: 'Erdos1160.SoclePairs.terminal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SoclePairs.terminal_le
