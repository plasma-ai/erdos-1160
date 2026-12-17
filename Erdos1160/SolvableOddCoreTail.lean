module

public import Erdos1160.SolvableOddCoreExtensionCount
public import Erdos1160.SmallOddCoreCatalog
public import Erdos1160.SolvableNineFifteenTailWeight
import Mathlib.Tactic.Ring

/-!
# Counting solvable groups at odd parts nine and fifteen
-/

@[expose] public section

open Finset

namespace Erdos1160

private def CoreFreeSolvable (Q : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable Q ∧ ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥

private def SolvableOddCoreExtension (q a b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  b ≤ a ∧ ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * q ∧ CoreFreeSolvable Q ∧
    ExtensionOfKernelOrder (2 ^ (a - b)) Q E

private theorem gWith_solvable_odd_core_branch_le (hcover : SmallOddActionCover)
    {q a b : ℕ} (hq : q = 9 ∨ q = 15) :
    gWith (SolvableOddCoreExtension q a b) (2 ^ a * q) ≤
      2 ^ (solvableOddCoreWeight b (a - b) + 25) * g (2 ^ (a - b)) := by
  by_cases hb : b ≤ a
  · let n := a - b
    have hcard : 2 ^ n * (2 ^ b * q) = 2 ^ a * q := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
    rw [← hcard]
    change gWith (fun E => SolvableOddCoreExtension q a b E) _ ≤ _
    simp only [SolvableOddCoreExtension, hb, true_and]
    have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le CoreFreeSolvable
      (2 ^ n) (2 ^ b * q) (g (2 ^ n) * 2 ^ (solvableOddCoreWeight b n + 8)) (by
        intro Q hQ hA
        let : Group.IsSolvable Q := hA.1
        exact gWith_extensionOfKernelOrder_smallOdd_coreFree_le hcover Q hq hQ hA.2)
    have hQcount : gWith CoreFreeSolvable (2 ^ b * q) ≤ 2 ^ 17 :=
      gWith_solvable_smallOdd_coreFree_le hq
    refine h.trans ((Nat.mul_le_mul_right _ hQcount).trans_eq ?_)
    conv_rhs =>
      rw [show solvableOddCoreWeight b n + 25 = 17 + (solvableOddCoreWeight b n + 8) by omega, pow_add]
    ring
  · simp [gWith, SolvableOddCoreExtension, hb]

private theorem exists_solvable_odd_core_extension {q a : ℕ} (hq : q = 9 ∨ q = 15)
    (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q) (hSolv : Group.IsSolvable E) :
    ∃ b : Fin 5, SolvableOddCoreExtension q a b E := by
  let : Group.IsSolvable E := hSolv
  let P : Sylow 2 E := default
  obtain ⟨b, hba, hQ, hb⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P hq hE
  have hb' : b < 5 := by rcases hq with rfl | rfl <;> simp at hb <;> omega
  let Q := FiniteGrp.of (E ⧸ P.normalCore)
  have hSolvQ : Group.IsSolvable Q := (isSolvable_iff_sylow_core_quotient P).mp hSolv
  have hfree : CoreFreeSolvable Q := ⟨hSolvQ, fun K hN hp =>
    @normal_pgroup_eq_bot_sylowCore_quotient _ _ 2 _ P K hN hp⟩
  have hqpos : 0 < q := by omega
  have hK : Nat.card P.normalCore = 2 ^ (a - b) := by
    have hprod := P.normalCore.card_mul_index
    rw [P.normalCore.index_eq_card, hQ, hE, ← mul_assoc] at hprod
    have hp' := Nat.eq_of_mul_eq_mul_right hqpos hprod
    rw [← Nat.sub_add_cancel hba, pow_add] at hp'
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hp'
  exact ⟨⟨b, hb'⟩, hba, Q, hQ, hfree,
    hK ▸ extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl _)⟩

/-- The five possible core exponents account for all solvable classes at
odd parts nine and fifteen. -/
theorem gWith_solvable_odd_nine_or_fifteen_le_of_odd_action_cover
    (hcover : SmallOddActionCover) {q a : ℕ} (hq : q = 9 ∨ q = 15) :
    gWith (fun G => Group.IsSolvable G) (2 ^ a * q) ≤
      ∑ b ∈ range 5, 2 ^ (solvableOddCoreWeight b (a - b) + 25) * g (2 ^ (a - b)) := by
  classical
  let X := classesWith (fun G => Group.IsSolvable G) (2 ^ a * q)
  let Y (b : Fin 5) := classesWith (SolvableOddCoreExtension q a b) (2 ^ a * q)
  have hY (x : X) : ∃ b, x.val ∈ Y b := by
    obtain ⟨E, ⟨hE, hSolv⟩, hcls⟩ := x.property
    obtain ⟨b, hb⟩ := exists_solvable_odd_core_extension hq E hE hSolv
    exact ⟨b, E, ⟨hE, hb⟩, hcls⟩
  let code (x : X) : Σ b : Fin 5, Y b := ⟨(hY x).choose, x.val, (hY x).choose_spec⟩
  have hinj : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun t : Σ b : Fin 5, Y b => t.2.val) h)
  let : ∀ b : Fin 5, Finite (Y b) := fun _ => classesWith_finite _ _
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ b : Fin 5, Y b) := Nat.card_le_card_of_injective code hinj
    _ = ∑ b : Fin 5, Nat.card (Y b) := Nat.card_sigma
    _ ≤ ∑ b : Fin 5, 2 ^ (solvableOddCoreWeight b (a - b) + 25) * g (2 ^ (a - b)) :=
      sum_le_sum fun b _ => gWith_solvable_odd_core_branch_le hcover hq
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun b => 2 ^ (solvableOddCoreWeight b (a - b) + 25) * g (2 ^ (a - b))) 5

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_odd_nine_or_fifteen_le_of_odd_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_odd_nine_or_fifteen_le_of_odd_action_cover
