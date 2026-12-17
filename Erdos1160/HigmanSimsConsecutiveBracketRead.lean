module

public import Erdos1160.HigmanSimsStoredChartWeightAttachment

import Erdos1160.HigmanSimsWeightedBracketCorrection

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {H : Type*} [Group H] {a k c : ℕ}

/-- The ordinary consecutive factor in the ambient quotient at weight a+1. -/
abbrev SimsReadLayer (H : Type*) [Group H] (a : ℕ) := simsWeightStrip H a (a + 1)

@[instance_reducible] def simsReadLayerCommGroup (H : Type*) [Group H] (i : ℕ) : CommGroup (SimsReadLayer H i) :=
  { (inferInstance : Group (SimsReadLayer H i)) with
    mul_comm := by
      intro u v
      obtain ⟨z, rfl⟩ := simsWeightStripMap_surjective H i (i + 1) v
      apply Subtype.ext
      by_cases hi : 0 < i
      · exact mem_center_iff.mp (simsWeightProjection_mem_center hi z.property) _
      · have he : i = 0 := by omega
        subst i
        have hz : simsWeightProjection H 1 (z : H) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (show (z : H) ∈ (⊤ : Subgroup H) from mem_top _)
        change (u : H ⧸ simsWeightSubgroup H 1) * simsWeightProjection H 1 (z : H) =
          simsWeightProjection H 1 (z : H) * (u : H ⧸ simsWeightSubgroup H 1)
        rw [hz, mul_one, one_mul] }

private theorem simsProjectedComm_congr_left (hk : 0 < k) (hc : c = a + k)
    (t t' z : H) (hz : z ∈ simsWeightSubgroup H k)
    (ht : simsWeightProjection H (a + 1) t = simsWeightProjection H (a + 1) t') :
    simsWeightProjection H (c + 1) ⁅t, z⁆ = simsWeightProjection H (c + 1) ⁅t', z⁆ := by
  let q := simsWeightProjection H (c + 1)
  let r := t'⁻¹ * t
  have hr : r ∈ simsWeightSubgroup H (a + 1) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change simsWeightProjection H (a + 1) (t'⁻¹ * t) = 1
    rw [map_mul, map_inv, ht, inv_mul_cancel]
  have hkill : q ⁅r, z⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
    (simsWeightCommutator_mem (Nat.succ_pos a) hk (by omega : c + 1 ≤ a + 1 + k) hr hz)
  have ht' : t' * r = t := by simp [r]
  calc
    q ⁅t, z⁆ = q ⁅t' * r, z⁆ := congrArg (fun v => q ⁅v, z⁆) ht'.symm
    _ = q ⁅t', z⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul]
      simp only [map_mul, map_inv, hkill, mul_one, mul_inv_cancel, one_mul]

theorem simsProjectedComm_congr (ha : 0 < a) (hk : 0 < k) (hc : c = a + k)
    (t t' : simsWeightSubgroup H a) (z z' : simsWeightSubgroup H k)
    (ht : simsWeightStripMap H a (a + 1) t = simsWeightStripMap H a (a + 1) t')
    (hz : simsWeightStripMap H k (k + 1) z = simsWeightStripMap H k (k + 1) z') :
    simsWeightProjection H (c + 1) ⁅(t : H), (z : H)⁆ =
      simsWeightProjection H (c + 1) ⁅(t' : H), (z' : H)⁆ := by
  have h₁ := simsProjectedComm_congr_left hk hc (t : H) t' z z.property (congrArg Subtype.val ht)
  have h₂ := simsProjectedComm_congr_left ha (by omega : c = k + a) (z : H) z' t'
    t'.property (congrArg Subtype.val hz)
  refine h₁.trans ?_
  have h := congrArg (fun v : H ⧸ simsWeightSubgroup H (c + 1) => v⁻¹) h₂
  simpa only [← map_inv, commutatorElement_inv] using h

noncomputable def simsReadLayerLift (x : SimsReadLayer H a) : simsWeightSubgroup H a :=
  (simsWeightStripMap_surjective H a (a + 1) x).choose

theorem simsReadLayerLift_spec (x : SimsReadLayer H a) :
    simsWeightStripMap H a (a + 1) (simsReadLayerLift x) = x :=
  (simsWeightStripMap_surjective H a (a + 1) x).choose_spec

/-- The ordinary positive-weight bracket, with an explicit final degree for cyclic transports. -/
noncomputable def simsConsecutiveBracket (ha : 0 < a) (hk : 0 < k) (hc : c = a + k)
    (x : SimsReadLayer H a) (y : SimsReadLayer H k) : SimsReadLayer H c :=
  simsWeightStripMap H c (c + 1)
    ⟨⁅(simsReadLayerLift x : H), (simsReadLayerLift y : H)⁆,
      simsWeightCommutator_mem ha hk hc.le (simsReadLayerLift x).property (simsReadLayerLift y).property⟩

theorem simsConsecutiveBracket_read (ha : 0 < a) (hk : 0 < k) (hc : c = a + k)
    (x : SimsReadLayer H a) (y : SimsReadLayer H k)
    (t : simsWeightSubgroup H a) (z : simsWeightSubgroup H k)
    (ht : simsWeightStripMap H a (a + 1) t = x) (hz : simsWeightStripMap H k (k + 1) z = y) :
    (simsConsecutiveBracket ha hk hc x y : H ⧸ simsWeightSubgroup H (c + 1)) =
      simsWeightProjection H (c + 1) ⁅(t : H), (z : H)⁆ :=
  simsProjectedComm_congr ha hk hc (simsReadLayerLift x) t (simsReadLayerLift y) z
    ((simsReadLayerLift_spec x).trans ht.symm) ((simsReadLayerLift_spec y).trans hz.symm)

end Erdos1160.Higman
