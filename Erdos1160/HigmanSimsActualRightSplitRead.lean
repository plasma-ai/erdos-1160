module

public import Erdos1160.HigmanSimsActualGradedDefect
public import Erdos1160.HigmanSimsConsecutiveBracketRead

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H] {F : ℕ → Subgroup (G × H)} {a k m ξ : ℕ}

/-- Two compatible cuts define a value in the actual consecutive factor of the right group. -/
structure SimsSplitReadCut (S : Subgroup (G × H)) (a ξ : ℕ) where
  low : simsWeightStrip G a (a + ξ) ≃* simsWeightStrip H a (a + ξ)
  high : simsWeightStrip G a (a + ξ + 1) ≃* simsWeightStrip H a (a + ξ + 1)
  inside : S ≤ simsWeightMatchedPairs low
  trunc : low.toMonoidHom.comp (simsWeightStripTruncate G (i := a) (j := a) le_rfl (Nat.le_succ (a + ξ))) =
    (simsWeightStripTruncate H (i := a) (j := a) le_rfl (Nat.le_succ (a + ξ))).comp high.toMonoidHom

namespace SimsSplitReadCut

variable {S : Subgroup (G × H)} (T : SimsSplitReadCut S a ξ)

noncomputable def read (ha : 0 < a) : S →* SimsReadLayer H (a + ξ) :=
  (simsWeightStripNextKernelEquiv H (Nat.le_add_right a ξ)).symm.toMonoidHom.comp
    ((simsMatchedFirstDefect T.low T.high T.trunc ha).comp (Subgroup.inclusion T.inside))

theorem read_high (ha : 0 < a) (v : S) (hv : (v : G × H) ∈ simsWeightMatchedAtCut T.high) :
    T.read ha v = 1 := by
  change (simsWeightStripNextKernelEquiv H (Nat.le_add_right a ξ)).symm
    (simsMatchedFirstDefect T.low T.high T.trunc ha (Subgroup.inclusion T.inside v)) = 1
  rw [simsMatchedFirstDefect_high T.low T.high T.trunc ha _ hv, map_one]

theorem read_right (ha : 0 < a) (v : S) (hv : (v : G × H).1 = 1) :
    (T.read ha v : H ⧸ simsWeightSubgroup H (a + ξ + 1)) =
      simsWeightProjection H (a + ξ + 1) (v : G × H).2 := by
  let K := simsWeightStripNextKernelEquiv H (Nat.le_add_right a ξ)
  let q := simsMatchedFirstDefect T.low T.high T.trunc ha (Subgroup.inclusion T.inside v)
  have hval : ((K (T.read ha v) : simsWeightStrip H a (a + ξ + 1)) :
    H ⧸ simsWeightSubgroup H (a + ξ + 1)) =
      ((q : simsWeightStrip H a (a + ξ + 1)) : H ⧸ simsWeightSubgroup H (a + ξ + 1)) := by
    have hread : T.read ha v = K.symm q := rfl
    rw [hread, K.apply_symm_apply]
  exact ((simsWeightStripNextKernelEquiv_val H (Nat.le_add_right a ξ) (T.read ha v)).symm.trans hval).trans
    (simsMatchedFirstDefect_right T.low T.high T.trunc ha (Subgroup.inclusion T.inside v) hv)

end SimsSplitReadCut

theorem simsSplitRead_kills_next (T : SimsSplitReadCut (F a) a ξ) (ha : 0 < a)
    (hnext : F (a + 1) ≤ simsWeightMatchedAtCut T.high)
    (v : F a) (hv : (v : G × H) ∈ F (a + 1)) : T.read ha v = 1 :=
  T.read_high ha v (hnext hv)

/-- Every split has the same right-tail leading class, the named defect of the unsplit input. -/
theorem simsSplit_tail_class (T : SimsSplitReadCut (F a) a ξ) (ha : 0 < a)
    (v : F a) (s : SimsHighRightSplit v T.high) :
    T.read ha v = simsWeightStripMap H (a + ξ) (a + ξ + 1) s.tail := by
  have h := congrArg (T.read ha) s.reconstruct
  rw [map_mul, T.read_high ha s.high s.high_mem, one_mul] at h
  refine h.trans (Subtype.ext ?_)
  have hfst : (s.right : G × H).1 = 1 := congrArg Prod.fst s.right_eq
  exact (T.read_right ha s.right hfst).trans
    (congrArg (simsWeightProjection H (a + ξ + 1)) (congrArg Prod.snd s.right_eq))

/-- The outer read of a right-only leg is the ordinary bracket of the inner defect
and the actual right leading class of the outer input. -/
theorem simsSplit_right_read (T : SimsSplitReadCut (F a) a ξ) (U : SimsSplitReadCut (F m) m ξ)
    (ha : 0 < a) (hk : 0 < k) (hm : 0 < m) (hdeg : m = a + k)
    (v : F a) (s : SimsHighRightSplit v T.high) (z : F k)
    (hz : (z : G × H).2 ∈ simsWeightSubgroup H k)
    (outer : F m) (hout : (outer : G × H) = ⁅(s.right : G × H), (z : G × H)⁆) :
    U.read hm outer = simsConsecutiveBracket (a := a + ξ) (by omega) hk
      (by omega : m + ξ = (a + ξ) + k) (T.read ha v)
      (simsWeightStripMap H k (k + 1) ⟨(z : G × H).2, hz⟩) := by
  rw [s.right_eq] at hout
  have hf : (outer : G × H).1 = 1 :=
    (congrArg Prod.fst hout).trans (commutatorElement_one_left _)
  apply Subtype.ext
  refine (U.read_right hm outer hf).trans ?_
  refine (congrArg (simsWeightProjection H (m + ξ + 1)) (congrArg Prod.snd hout)).trans ?_
  exact (simsConsecutiveBracket_read (a := a + ξ) (by omega) hk (by omega : m + ξ = (a + ξ) + k)
    (T.read ha v) _ s.tail ⟨(z : G × H).2, hz⟩ (simsSplit_tail_class T ha v s).symm rfl).symm

end Erdos1160.Higman
