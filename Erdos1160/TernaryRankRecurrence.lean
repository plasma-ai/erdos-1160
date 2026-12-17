module

public import Erdos1160.TernaryRankCentralExtension
import all Erdos1160.OddExtensionFibers
import Erdos1160.OrderTwoHundredFortyThreeCentralQuotient
import Mathlib.Data.Fintype.BigOperators

/-!
# Summing central extension bounds at fixed ternary rank
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos1160

/-- A uniform central extension count over the ternary quotients of fixed
rank gives the recurrence at the next order and the same rank. -/
theorem gWith_ternary_pow_rank_eq_succ_le {n d A : ℕ} (hd : d ≤ n)
    (hA : ∀ Q : FiniteGrp.{0}, Nat.card Q = 3 ^ n → Group.rank Q = d →
      gWith (HasCentralExtension (Multiplicative (ZMod 3)) Q) (3 ^ (n + 1)) ≤ A) :
    gWith (fun G => Group.rank G = d) (3 ^ (n + 1)) ≤
      gWith (fun G => Group.rank G = d) (3 ^ n) * A := by
  classical
  let P (G : FiniteGrp.{0}) := Group.rank G = d
  let Y := classesWith P (3 ^ n)
  let : Finite Y := classesWith_finite _ _
  let : Fintype Y := Fintype.ofFinite _
  have hrep (y : Y) : ∃ Q : FiniteGrp.{0}, Nat.card Q = 3 ^ n ∧
      Group.rank Q = d ∧ cls Q = y.val := by
    obtain ⟨Q, ⟨hQ, hR⟩, hcls⟩ := y.property
    exact ⟨Q, hQ, hR, hcls⟩
  let Q (y : Y) := (hrep y).choose
  let E (y : Y) := HasCentralExtension (Multiplicative (ZMod 3)) (Q y)
  have hcover : gWith P (3 ^ (n + 1)) ≤ ∑ y : Y, gWith (E y) (3 ^ (n + 1)) := by
    apply gWith_le_sum_of_cover
    intro G hG hR
    obtain ⟨Q₀, hQ₀, hR₀, hExt⟩ := exists_ternary_central_extension_same_rank G hG (hR.symm ▸ hd)
    let y : Y := ⟨cls Q₀, Q₀, ⟨hQ₀, hR₀.trans hR⟩, rfl⟩
    have hcls : cls (Q y) = cls Q₀ := (hrep y).choose_spec.2.2
    obtain ⟨e⟩ := (cls_eq_iff (Q y) Q₀).mp hcls
    exact ⟨y, hExt.changeQuotient e.symm⟩
  calc
    _ ≤ ∑ y : Y, gWith (E y) (3 ^ (n + 1)) := hcover
    _ ≤ ∑ _ : Y, A := sum_le_sum fun y _ =>
      hA (Q y) (hrep y).choose_spec.1 (hrep y).choose_spec.2.1
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
      rfl

/-- info: 'Erdos1160.gWith_ternary_pow_rank_eq_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_ternary_pow_rank_eq_succ_le

end Erdos1160
