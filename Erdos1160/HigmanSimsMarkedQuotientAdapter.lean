module

public import Erdos1160.PrimeRelativeMarkedEquiv

/-!
# Quotient marks from a prefix containing the kernel
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G H Q R : Type*} [Group G] [Group H] [Group Q] [Group R]

private theorem map_simsGeneratorPrefix {n : ℕ} (q : G →* Q) (x : Fin n → G)
    (i : ℕ) : (generatorPrefix x i).map q = generatorPrefix (q ∘ x) i := by
  rw [generatorPrefix, generatorPrefix, MonoidHom.map_closure, Set.image_image]
  rfl

private theorem simsGeneratorPrefix_eq_bot_of_killed {n : ℕ} (q : G →* Q)
    (x : Fin n → G) (i : ℕ) (hkill : ∀ j : Fin n, j.val < i → q (x j) = 1) :
    generatorPrefix (q ∘ x) i = ⊥ := by
  apply le_antisymm _ bot_le
  rw [generatorPrefix, closure_le]
  rintro _ ⟨j, hj, rfl⟩
  exact Subgroup.mem_bot.mpr (hkill j hj)

/-- Quotient marks from the kernel prefix have relative order one. Later
marks keep their relative orders because their prefixes contain the kernel. -/
theorem simsGeneratorPrefix_relIndex_of_kernel_prefix {n : ℕ} (q : G →* Q)
    (x : Fin n → G) (r : Fin n → ℕ) (i : ℕ)
    (hker : q.ker ≤ generatorPrefix x i)
    (hkill : ∀ j : Fin n, j.val < i → q (x j) = 1)
    (hr : ∀ j : Fin n, (generatorPrefix x j.val).relIndex
      (generatorPrefix x (j.val + 1)) = r j) (j : Fin n) :
    (generatorPrefix (q ∘ x) j.val).relIndex (generatorPrefix (q ∘ x) (j.val + 1)) =
      if j.val < i then 1 else r j := by
  by_cases hj : j.val < i
  · have hprev := simsGeneratorPrefix_eq_bot_of_killed q x j.val
      (fun k hk => hkill k (hk.trans hj))
    have hnext := simsGeneratorPrefix_eq_bot_of_killed q x (j.val + 1)
      (fun k hk => hkill k (lt_of_lt_of_le hk (Nat.succ_le_of_lt hj)))
    rw [ite_eq_left hj, hprev, hnext, Subgroup.relIndex_self]
  · have hprev := hker.trans (generatorPrefix_mono x (Nat.le_of_not_gt hj))
    have hnext := hprev.trans (generatorPrefix_mono x (Nat.le_succ j.val))
    rw [ite_eq_right hj, ← map_simsGeneratorPrefix, ← map_simsGeneratorPrefix,
      Subgroup.relIndex_map_map, sup_eq_left.mpr hprev, sup_eq_left.mpr hnext, hr j]

private theorem closure_simsProjectedMarks_eq_top {n : ℕ} (q : G →* Q)
    (hq : Function.Surjective q) (x : Fin n → G) (hx : closure (Set.range x) = ⊤) :
    closure (Set.range (q ∘ x)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure, hx, Subgroup.map_top_of_surjective q hq]

/-- Common projected triangular words give a marked equivalence of the
quotients. The two groups may have different relative orders in the kernel. -/
theorem exists_simsMarkedQuotientEquiv_of_kernel_prefix [Finite Q] [Finite R]
    {n : ℕ} (q : G →* Q) (p : H →* R) (hq : Function.Surjective q)
    (hp : Function.Surjective p) (x : Fin n → G) (y : Fin n → H)
    (hx : closure (Set.range x) = ⊤) (hy : closure (Set.range y) = ⊤)
    (i : ℕ) (hqx : q.ker ≤ generatorPrefix x i) (hpy : p.ker ≤ generatorPrefix y i)
    (hkx : ∀ j : Fin n, j.val < i → q (x j) = 1)
    (hky : ∀ j : Fin n, j.val < i → p (y j) = 1)
    (r : Fin n → ℕ) (s : Fin n → ℕ) (hrs : ∀ j : Fin n, i ≤ j.val → r j = s j)
    (hr : ∀ j : Fin n, (generatorPrefix x j.val).relIndex
      (generatorPrefix x (j.val + 1)) = r j)
    (hs : ∀ j : Fin n, (generatorPrefix y j.val).relIndex
      (generatorPrefix y (j.val + 1)) = s j)
    (hpos : ∀ j : Fin n, i ≤ j.val → 0 < r j)
    (c : RelativeTriangularWords n)
    (hcx : c.RealizedBy (fun j => if j.val < i then 1 else r j) (q ∘ x))
    (hcy : c.RealizedBy (fun j => if j.val < i then 1 else r j) (p ∘ y)) :
    ∃ e : Q ≃* R, ∀ j, e (q (x j)) = p (y j) := by
  let t (j : Fin n) := if j.val < i then 1 else r j
  have ht (j : Fin n) : 0 < t j := by
    by_cases hj : j.val < i
    · simp [t, hj]
    · simpa [t, hj] using hpos j (Nat.le_of_not_gt hj)
  have htx := simsGeneratorPrefix_relIndex_of_kernel_prefix q x r i hqx hkx hr
  have hty (j : Fin n) : (generatorPrefix (p ∘ y) j.val).relIndex
      (generatorPrefix (p ∘ y) (j.val + 1)) = t j := by
    rw [simsGeneratorPrefix_relIndex_of_kernel_prefix p y s i hpy hky hs j]
    by_cases hj : j.val < i
    · simp [t, hj]
    · simp [t, hj, hrs j (Nat.le_of_not_gt hj)]
  have hxq := closure_simsProjectedMarks_eq_top q hq x hx
  have hyp := closure_simsProjectedMarks_eq_top p hp y hy
  exact exists_markedMulEquiv_of_relativeWords c t ht (q ∘ x) (p ∘ y) hxq hyp
    (card_eq_prod_of_generatorPrefix_relIndex _ t hxq htx)
    (card_eq_prod_of_generatorPrefix_relIndex _ t hyp hty) hcx hcy

end Erdos1160.Higman
