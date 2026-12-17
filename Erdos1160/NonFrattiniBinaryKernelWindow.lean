module

public import Erdos1160.InductiveComplementedKernelSum
public import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Minimal abelian binary kernels outside the Frattini subgroup -/

public section

open Subgroup
open scoped Pointwise

namespace Erdos1160

/-- An abelian minimal normal subgroup outside the Frattini subgroup has a complement. -/
theorem exists_complement_of_abelian_minimal_normal_not_le_frattini {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hmin : ∀ A : Subgroup G, A.Normal → A ≤ N → A = ⊥ ∨ A = N)
    (hfr : ¬ N ≤ frattini G) : ∃ K : Subgroup G, N.IsComplement' K := by
  classical
  have hm : ∃ K : Subgroup G, IsCoatom K ∧ ¬ N ≤ K := by
    by_contra! h
    apply hfr
    simp only [frattini,Order.radical,le_iInf_iff]
    exact fun K hK => h K hK
  obtain ⟨K,hK,hNK⟩ := hm
  have htop : N ⊔ K = ⊤ := hK.2 _ (lt_of_le_of_ne le_sup_right (fun h => hNK (h ▸ le_sup_left)))
  let A := N ⊓ K
  have hN : N ≤ normalizer (A : Set G) :=
    ((Subgroup.le_centralizer N).trans (centralizer_le (show A ≤ N from inf_le_left))).trans
      (centralizer_le_normalizer _)
  have hK' : K ≤ normalizer (A : Set G) :=
    (le_inf Subgroup.le_normalizer_of_normal K.le_normalizer).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hA : A.Normal := Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (htop ▸ sup_le hN hK'))
  obtain h | h := hmin A hA inf_le_left
  · refine ⟨K,Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr h) ?_⟩
    rw [←Subgroup.coe_mul_of_right_le_normalizer_left N K Subgroup.le_normalizer_of_normal,htop]
    rfl
  · exact (hNK (h ▸ (show A ≤ K from inf_le_right))).elim

/-- An actual minimal abelian normal subgroup in the size interval suffices whenever it
lies outside the Frattini subgroup. -/
theorem complementedBinaryKernelWindow_of_minimal_normal (G : FiniteGrp.{0}) (N : Subgroup G)
    [N.Normal] [IsMulCommutative N] {r m : ℕ} (hN : Nat.card N = 2^r) (hr : 55 ≤ r)
    (hm : 5*r ≤ m) (hmin : ∀ A : Subgroup G, A.Normal → A ≤ N → A = ⊥ ∨ A = N)
    (hfr : ¬ N ≤ frattini G) : HasComplementedBinaryKernelInWindow m G := by
  obtain ⟨K,hK⟩ := exists_complement_of_abelian_minimal_normal_not_le_frattini N hmin hfr
  exact ⟨r,hr,hm,N,K,inferInstance,hN,hK⟩

end Erdos1160

/-- info: 'Erdos1160.complementedBinaryKernelWindow_of_minimal_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.complementedBinaryKernelWindow_of_minimal_normal
