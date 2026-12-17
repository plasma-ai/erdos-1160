module

public import Erdos1160.HigmanSimsActualRightSplitRead

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H] {F : ℕ → Subgroup (G × H)} {a ξ : ℕ}

theorem simsMatched_swap_mem {j c : ℕ} (E : simsWeightStrip G j c ≃* simsWeightStrip H j c)
    {v : G × H} (hv : v ∈ simsWeightMatchedAtCut E) : v.swap ∈ simsWeightMatchedAtCut E.symm := by
  obtain ⟨⟨hf, hs⟩, x, hx, hy⟩ := mem_simsMatchedPairs.mp hv
  refine mem_simsMatchedPairs.mpr ⟨⟨hs, hf⟩, E x, hy, ?_⟩
  change (E.symm (E x) : G ⧸ simsWeightSubgroup G c) = simsWeightProjection G c v.1
  simpa only [E.symm_apply_apply] using hx

/-- A high matched representative can be chosen over any ordinary class on the right. -/
theorem exists_simsRightHighRepresentative (T : SimsSplitReadCut (F a) a ξ)
    (hT : simsWeightMatchedAtCut T.high ≤ F a) (v : SimsReadLayer H a) :
    ∃ w : F a, (w : G × H) ∈ simsWeightMatchedAtCut T.high ∧
      simsWeightProjection H (a + 1) (w : G × H).2 = (v : H ⧸ simsWeightSubgroup H (a + 1)) := by
  let z := simsReadLayerLift v
  obtain ⟨w, hw⟩ := simsWeightMatchedAtCut_first_surjective T.high.symm z
  have hmem : (w : H × G).swap ∈ simsWeightMatchedAtCut T.high :=
    simsMatched_swap_mem T.high.symm w.property
  refine ⟨⟨(w : H × G).swap, hT hmem⟩, hmem, ?_⟩
  have hz : (w : H × G).1 = (z : H) := congrArg Subtype.val hw
  exact (congrArg (simsWeightProjection H (a + 1)) hz).trans (congrArg Subtype.val (simsReadLayerLift_spec v))

/-- The same-cut diagram also permits replacing high representatives with the same right class. -/
theorem simsMatched_high_div_mem_next_of_right {a c : ℕ} (hc : a + 1 ≤ c)
    (E : simsWeightStrip G a c ≃* simsWeightStrip H a c)
    (N : simsWeightStrip G (a + 1) c ≃* simsWeightStrip H (a + 1) c)
    (hd : E.toMonoidHom.comp (simsWeightStripTruncate G (Nat.le_succ a) (le_rfl : c ≤ c)) =
      (simsWeightStripTruncate H (Nat.le_succ a) (le_rfl : c ≤ c)).comp N.toMonoidHom)
    (u v : simsWeightMatchedAtCut E)
    (hz : simsWeightProjection H (a + 1) (u : G × H).2 = simsWeightProjection H (a + 1) (v : G × H).2) :
    (u : G × H) / (v : G × H) ∈ simsWeightMatchedAtCut N := by
  let f := simsWeightStripTruncate G (Nat.le_succ a) (le_rfl : c ≤ c)
  let g := simsWeightStripTruncate H (Nat.le_succ a) (le_rfl : c ≤ c)
  have hd' : E.symm.toMonoidHom.comp g = f.comp N.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    apply E.injective
    change E (E.symm (g x)) = E (f (N.symm x))
    rw [E.apply_symm_apply]
    have h : E (f (N.symm x)) = g (N (N.symm x)) := DFunLike.congr_fun hd (N.symm x)
    simpa only [N.apply_symm_apply] using h.symm
  let u' : simsWeightMatchedAtCut E.symm := ⟨(u : G × H).swap, simsMatched_swap_mem E u.property⟩
  let v' : simsWeightMatchedAtCut E.symm := ⟨(v : G × H).swap, simsMatched_swap_mem E v.property⟩
  have hh := simsMatched_high_div_mem_next hc E.symm N.symm hd' u' v' hz
  exact simsMatched_swap_mem N.symm hh

/-- At positive excess the high part and the unsplit input have the same right leading class. -/
theorem simsSplit_high_rightLeading (hξ : 0 < ξ) (T : SimsSplitReadCut (F a) a ξ)
    (v : F a) (s : SimsHighRightSplit v T.high) :
    simsWeightProjection H (a + 1) (s.high : G × H).2 = simsWeightProjection H (a + 1) (v : G × H).2 := by
  have ht : simsWeightProjection H (a + 1) (s.tail : H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (simsWeightSubgroup_antitone (by omega : a + 1 ≤ a + ξ) s.tail.property)
  have hr : (s.right : G × H).2 = (s.tail : H) := congrArg Prod.snd s.right_eq
  have hrec := congrArg (fun p : F a => (p : G × H).2) s.reconstruct
  change (v : G × H).2 = (s.high : G × H).2 * (s.right : G × H).2 at hrec
  rw [hrec, map_mul, hr, ht, mul_one]

end Erdos1160.Higman
