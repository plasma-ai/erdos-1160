module

public import Erdos1160.HigmanSimsStoredChartWeightAttachment
public import Erdos1160.HigmanSimsCentralDigitAttachment
public import Erdos1160.HigmanSimsNextCutKernel

/-!
# The two next-cut maps of a degreewise matched pair
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- First coordinate of a matched pair, read in any cut of its strip. -/
def simsMatchedPairStripFst {i ξ : ℕ}
    (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ)) (cut : ℕ) :
    simsWeightMatchedPairs e →* simsWeightStrip G i cut :=
  (simsWeightStripMap G i cut).comp (((MonoidHom.fst G H).comp (simsWeightMatchedPairs e).subtype).codRestrict
    (simsWeightSubgroup G i) fun z => (mem_simsMatchedPairs.mp z.property).1.1)

/-- Second coordinate of a matched pair, read in any cut of its strip. -/
def simsMatchedPairStripSnd {i ξ : ℕ}
    (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ)) (cut : ℕ) :
    simsWeightMatchedPairs e →* simsWeightStrip H i cut :=
  (simsWeightStripMap H i cut).comp (((MonoidHom.snd G H).comp (simsWeightMatchedPairs e).subtype).codRestrict
    (simsWeightSubgroup H i) fun z => (mem_simsMatchedPairs.mp z.property).1.2)

private theorem simsMatchedPairStrip_eq {i ξ : ℕ}
    (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (z : simsWeightMatchedPairs e) :
    e (simsMatchedPairStripFst e (i + ξ) z) = simsMatchedPairStripSnd e (i + ξ) z := by
  obtain ⟨_, a, h₀, h₁⟩ := mem_simsMatchedPairs.mp z.property
  have ha : simsMatchedPairStripFst e (i + ξ) z = a := Subtype.ext h₀.symm
  exact (congrArg e ha).trans (Subtype.ext h₁)

/-- The high-cut maps agree after truncation, as a consequence of the
low-cut match and the commutation of the marked comparisons. -/
theorem simsMatchedPairNextCut_agrees_after_truncate {i ξ : ℕ}
    (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (E : simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1))
    (h : e.toMonoidHom.comp (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))) =
      (simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))).comp E.toMonoidHom)
    (z : simsWeightMatchedPairs e) :
    let q := simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))
    q (simsMatchedPairStripSnd e (i + ξ + 1) z) = q (E (simsMatchedPairStripFst e (i + ξ + 1) z)) := by
  let q := simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))
  let p := simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))
  have h₀ : p (simsMatchedPairStripFst e (i + ξ + 1) z) = simsMatchedPairStripFst e (i + ξ) z :=
    simsWeightStripTruncate_map_mark le_rfl (Nat.le_succ (i + ξ)) _ _ rfl
  have h₁ : q (simsMatchedPairStripSnd e (i + ξ + 1) z) = simsMatchedPairStripSnd e (i + ξ) z :=
    simsWeightStripTruncate_map_mark le_rfl (Nat.le_succ (i + ξ)) _ _ rfl
  have hE : e (p (simsMatchedPairStripFst e (i + ξ + 1) z)) =
      q (E (simsMatchedPairStripFst e (i + ξ + 1) z)) := DFunLike.congr_fun h _
  change q (simsMatchedPairStripSnd e (i + ξ + 1) z) = q (E (simsMatchedPairStripFst e (i + ξ + 1) z))
  rw [← hE, h₀, h₁, simsMatchedPairStrip_eq]

/-- On the next matched degree the two higher-cut maps already agree.
The diagram compares two strips at the same cut. -/
theorem simsMatchedPairNextCut_agrees_on_next_degree {i ξ : ℕ}
    (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (E : simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1))
    (eNext : simsWeightStrip G (i + 1) (i + 1 + ξ) ≃* simsWeightStrip H (i + 1) (i + 1 + ξ))
    (hcut : i + ξ + 1 ≤ i + 1 + ξ)
    (h : E.toMonoidHom.comp (simsWeightStripTruncate G (Nat.le_succ i) hcut) =
      (simsWeightStripTruncate H (Nat.le_succ i) hcut).comp eNext.toMonoidHom)
    (z : simsWeightMatchedPairs e) (hz : (z : G × H) ∈ simsWeightMatchedPairs eNext) :
    simsMatchedPairStripSnd e (i + ξ + 1) z = E (simsMatchedPairStripFst e (i + ξ + 1) z) := by
  let w : simsWeightMatchedPairs eNext := ⟨(z : G × H), hz⟩
  let p := simsWeightStripTruncate G (Nat.le_succ i) hcut
  let q := simsWeightStripTruncate H (Nat.le_succ i) hcut
  have h₀ : p (simsMatchedPairStripFst eNext (i + 1 + ξ) w) = simsMatchedPairStripFst e (i + ξ + 1) z :=
    simsWeightStripTruncate_map_mark (Nat.le_succ i) hcut _ _ rfl
  have h₁ : q (simsMatchedPairStripSnd eNext (i + 1 + ξ) w) = simsMatchedPairStripSnd e (i + ξ + 1) z :=
    simsWeightStripTruncate_map_mark (Nat.le_succ i) hcut _ _ rfl
  have hE : E (p (simsMatchedPairStripFst eNext (i + 1 + ξ) w)) =
      q (eNext (simsMatchedPairStripFst eNext (i + 1 + ξ) w)) := DFunLike.congr_fun h _
  rw [simsMatchedPairStrip_eq, h₀, h₁] at hE
  exact hE.symm

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsMatchedPairNextCut_agrees_on_next_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsMatchedPairNextCut_agrees_on_next_degree
