module

public import Erdos1160.CentralPresentationInversionCount
public import Erdos1160.OrderTwoHundredFortyThreeNonabelian
public import Mathlib.GroupTheory.PresentedGroup
import all Erdos1160.OddExtensionFibers
import all Erdos1160.OrderEightyOneShortClassTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Forced central relators in rank-three quotients of order 81

A commutator that agrees with a cube modulo the central kernel commutes
with the base of that cube. When the central quotient generator has the
cube in question, the two commutator coordinates are both trivial.
-/

@[expose] public section

open CategoryTheory
open scoped commutatorElement

namespace Erdos1160

/-- The short relators for the three rank-three quotient models. -/
@[no_expose] def order243RankThreeRelator (i : Fin 3) : Fin 7 → FreeGroup (Fin 3) :=
  ![order81RankThreeClassTwoRelator 0 0 0, order81RankThreeClassTwoRelator 1 0 0,
    order81RankThreeClassTwoRelator 0 0 1] i

private theorem fixed_centralKernelThree : ∀ a : CentralKernelThree, a = a⁻¹ → a = 1 := by
  change ∀ a : ZMod 3, a = -a → a = 0
  decide +kernel

private theorem cube_centralKernelThree (a : CentralKernelThree) : a ^ 3 = 1 := by
  apply Multiplicative.toAdd.injective
  change (3 : ℕ) • a.toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private def forcedIndices (i : Fin 3) : Finset (Fin 7) :=
  ![∅, {3}, {3, 4}] i

private def admissible (i : Fin 3) : Subgroup (Fin 7 → CentralKernelThree) where
  carrier := {a | ∀ j ∈ forcedIndices i, a j = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun ha hb j hj => by rw [Pi.mul_apply, ha j hj, hb j hj, one_mul]
  inv_mem' := fun ha j hj => by rw [Pi.inv_apply, ha j hj, inv_one]

private theorem card_admissible_le (i : Fin 3) :
    Nat.card (admissible i) ≤ 3 ^ (![7, 6, 5] : Fin 3 → ℕ) i := by
  let D := {j : Fin 7 // j ∉ forcedIndices i}
  let f (a : admissible i) (j : D) := a.val j.val
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ forcedIndices i
    · exact (a.property j hj).trans (b.property j hj).symm
    · exact congrFun h (⟨j, hj⟩ : D)
  have hD : Nat.card D = (![7, 6, 5] : Fin 3 → ℕ) i := by
    rw [Nat.card_eq_fintype_card]
    fin_cases i <;> decide +kernel
  have hcard : Nat.card CentralKernelThree = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_fun, hD, hcard])

private theorem commute_of_power_defect {E : Type} [Group E] {x z a : E}
    (ha : Commute a x) (hx : x ^ 3 * z⁻¹ = a) :
    Commute z x := by
  have hz : z = a⁻¹ * x ^ 3 := by
    rw [← hx]
    group
  rw [hz]
  exact (ha.inv_left).mul_left ((Commute.refl x).pow_left 3)

private theorem commute_cube_of_central_commutator {E : Type} [Group E] {w x : E}
    (hw : Commute w ⁅w, x⁆) (h3 : ⁅w, x⁆ ^ 3 = 1) :
    Commute (w ^ 3) x := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← hw.commutatorElement_pow_left 3, h3]

private theorem code_mem_admissible {E : Type} [Group E] (i : Fin 3)
    (S : GroupExtension CentralKernelThree E (PresentedGroup (Set.range (order243RankThreeRelator i))))
    (q : FreeGroup (Fin 3) →* PresentedGroup (Set.range (order243RankThreeRelator i)))
    (hr : q.ker = Subgroup.normalClosure (Set.range (order243RankThreeRelator i)))
    (u : FreeGroup (Fin 3) →* E) (hu : S.rightHom.comp u = q)
    (hcent : ∀ a e, Commute (S.inl a) e) :
    S.centralRelatorCode (order243RankThreeRelator i) hr u hu ∈ admissible i := by
  let x := u (FreeGroup.of 0)
  let y := u (FreeGroup.of 1)
  let w := u (FreeGroup.of 2)
  let z := (x * y)⁻¹ * (y * x)
  let a := S.centralRelatorCode (order243RankThreeRelator i) hr u hu
  have hval (j : Fin 7) : S.inl (a j) = u (order243RankThreeRelator i j) :=
    S.inl_centralRelatorCode _ hr u hu j
  have hcheck (j : Fin 7) (h : u (order243RankThreeRelator i j) = 1) : a j = 1 :=
    S.inl_injective ((hval j).trans (h.trans S.inl.map_one.symm))
  have hz_comm (j : Fin 7) {t : E} (h : u (order243RankThreeRelator i j) = ⁅z, t⁆)
      (hz : Commute z t) : a j = 1 := hcheck j (h.trans hz.commutator_eq)
  fin_cases i
  · intro j hj
    exact (Finset.notMem_empty j hj).elim
  · intro j hj
    have hj' : j = 3 := by simpa [forcedIndices] using hj
    subst j
    have h₀ : S.inl (a 0) = x ^ 3 * z⁻¹ := by
      simpa [order243RankThreeRelator, order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, z] using hval 0
    apply hz_comm 3 (t := x)
    · simp [order243RankThreeRelator, order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, z,
        commutatorElement_def, mul_inv_rev, mul_assoc]
    · exact commute_of_power_defect (hcent _ x) h₀.symm
  · have hw₀ : S.inl (a 2) = w ^ 3 * z⁻¹ := by
      simpa [order243RankThreeRelator, order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, w, z] using hval 2
    have hw₁ : S.inl (a 5) = ⁅w, x⁆ := by
      simpa [order243RankThreeRelator, order81RankThreeClassTwoRelator, w, x, commutatorElement_def,
        mul_inv_rev, mul_assoc] using hval 5
    have hw₂ : S.inl (a 6) = ⁅w, y⁆ := by
      simpa [order243RankThreeRelator, order81RankThreeClassTwoRelator, w, y, commutatorElement_def,
        mul_inv_rev, mul_assoc] using hval 6
    have hpair {t : E} {j : Fin 7} (hj : S.inl (a j) = ⁅w, t⁆) : Commute z t := by
      have h3 : ⁅w, t⁆ ^ 3 = 1 := by
        rw [← hj, ← map_pow, cube_centralKernelThree, map_one]
      have hc : Commute w ⁅w, t⁆ := by rw [← hj]; exact (hcent (a j) w).symm
      have hwt : Commute (w ^ 3) t := commute_cube_of_central_commutator hc h3
      have hz : z = (S.inl (a 2))⁻¹ * w ^ 3 := by rw [hw₀]; group
      rw [hz]
      exact (hcent (a 2) t).inv_left.mul_left hwt
    intro j hj
    have hj' : j = 3 ∨ j = 4 := by simpa [forcedIndices] using hj
    rcases hj' with rfl | rfl
    · apply hz_comm 3 _ (hpair hw₁)
      simp [order243RankThreeRelator, order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, z,
        commutatorElement_def, mul_inv_rev, mul_assoc]
    · apply hz_comm 4 _ (hpair hw₂)
      simp [order243RankThreeRelator, order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, z,
        commutatorElement_def, mul_inv_rev, mul_assoc]

/-- The three rank-three models have at most 1,581 central extension classes in total. -/
theorem gWith_order243_rank_three_relators_le (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 243 → P G →
      ∃ i, HasCentralExtension CentralKernelThree (PresentedGroup (Set.range (order243RankThreeRelator i))) G) :
    gWith P 243 ≤ 1581 := by
  let Q (i : Fin 3) := PresentedGroup (Set.range (order243RankThreeRelator i))
  let QP (i : Fin 3) := HasCentralExtension CentralKernelThree (Q i)
  calc
    _ ≤ ∑ i, gWith (QP i) 243 := gWith_le_sum_of_cover P QP 243 hcover
    _ ≤ ∑ i : Fin 3, ((3 ^ (![7, 6, 5] : Fin 3 → ℕ) i + 1) / 2 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      let q := PresentedGroup.mk (Set.range (order243RankThreeRelator i))
      have hker : q.ker = Subgroup.normalClosure (Set.range (order243RankThreeRelator i)) := QuotientGroup.ker_mk' _
      have h := twice_gWith_central_presentation_le 243 q (PresentedGroup.mk_surjective _)
        (order243RankThreeRelator i) hker (admissible i) fixed_centralKernelThree (QP i) (by
          intro E _ hE
          obtain ⟨S, hc⟩ := hE
          exact ⟨S, S.freeLift q, S.rightHom_comp_freeLift q, hc, code_mem_admissible i S q hker _ _ hc⟩)
      have hcard := card_admissible_le i
      omega
    _ = 1581 := by decide

end Erdos1160

/--
info: 'Erdos1160.gWith_order243_rank_three_relators_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order243_rank_three_relators_le
