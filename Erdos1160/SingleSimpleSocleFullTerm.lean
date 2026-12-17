module

public import Erdos1160.SingleSimpleSocleClassBudget
import Erdos1160.SimplePrimeGenerationRank
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Finset

namespace Erdos1160

/-- The full simple socle contributes its class count once, since the outer subgroup has order one. -/
theorem radical_free_le_simple_add_proper_socle_cost {n b : ℕ} (hn : 1 < n) (S : Finset ℕ)
    (A C : ℕ → ℕ) (hfresh : n ∉ S)
    (hclass : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H →
      Nat.card H ∣ n → Nat.card H = n ∨ Nat.card H ∈ S)
    (hpair : ∀ a ∈ insert n S, ∀ b ∈ insert n S, ¬ a * b ∣ n)
    (hAut : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H ∈ S →
      Nat.card (MulAut H) ≤ A (Nat.card H))
    (hcap : ∀ s ∈ S, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ C s)
    (hfull : gWith (fun G => IsSimpleGroup G) n ≤ b) :
    gWith (fun G => solvableRadical G = ⊥) n ≤
      b + ∑ s ∈ S, C s * (A s / s) ^ (n / s).primeFactorsList.length := by
  classical
  let A' (s : ℕ) := if s = n then n ^ n else A s
  let C' (s : ℕ) := if s = n then b else C s
  have ha (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hna : ¬ IsMulCommutative H)
      (hm : Nat.card H ∈ insert n S) : Nat.card (MulAut H) ≤ A' (Nat.card H) := by
    rcases mem_insert.mp hm with he | hs
    · let f (e : MulAut H) : H → H := e
      have h := Nat.card_le_card_of_injective f (show Function.Injective f from fun _ _ h =>
        MulEquiv.ext (congrFun h))
      simpa only [Nat.card_fun, he, A', ite_eq_left rfl] using h
    · have hne : Nat.card H ≠ n := fun he => hfresh (he ▸ hs)
      simpa only [A', ite_eq_right hne] using hAut H hi hna hs
  have hc (s : ℕ) (hs : s ∈ insert n S) : gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ C' s := by
    rcases mem_insert.mp hs with rfl | h
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans (by simpa only [C', ite_eq_left rfl] using hfull)
    · have hne : s ≠ n := fun he => hfresh (he ▸ h)
      simpa only [C', ite_eq_right hne] using hcap s h
  have hh := radical_free_le_single_simple_socle_cost hn (insert n S) A' C'
    (fun H hi hns hd => mem_insert.mpr (hclass H hi hns hd)) hpair ha hc
  rw [sum_insert hfresh] at hh
  simp only [C', A', ite_eq_left rfl, Nat.div_self (by omega : 0 < n), Nat.primeFactorsList_one,
    List.length_nil, pow_zero, mul_one] at hh
  refine hh.trans_eq (congrArg (b + ·) (sum_congr rfl fun s hs => ?_))
  have hne : s ≠ n := fun he => hfresh (he ▸ hs)
  simp only [ite_eq_right hne]

end Erdos1160
