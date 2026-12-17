module

public import Erdos1160.HigmanSimsMatchedSameCut
public import Erdos1160.HigmanSimsMatchedPairNextCut
public import Erdos1160.HigmanSimsCentralDigitAttachment
public import Erdos1160.HigmanSimsNextCutMarkedKernel

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- A pair supported on the right lies in a matched strip exactly at
the actual cutoff on the right. -/
theorem simsMatched_rightOnly_iff {i d : ℕ} (hid : i ≤ d)
    (e : simsWeightStrip G i d ≃* simsWeightStrip H i d) (b : H) :
    ((1 : G), b) ∈ simsWeightMatchedAtCut e ↔ b ∈ simsWeightSubgroup H d := by
  constructor
  · intro hb
    obtain ⟨_, a, hfirst, hsecond⟩ := mem_simsMatchedPairs.mp hb
    have ha : a = 1 := Subtype.ext (by simpa only [Prod.fst, map_one, coe_one] using hfirst)
    have hq : simsWeightProjection H d b = 1 := by
      simpa only [Prod.snd, ha, map_one, coe_one] using hsecond.symm
    exact (QuotientGroup.eq_one_iff _).mp hq
  · intro hb
    refine mem_simsMatchedPairs.mpr ⟨⟨one_mem _, simsWeightSubgroup_antitone hid hb⟩, 1, ?_, ?_⟩
    · simp only [coe_one, map_one]
    · change (e 1 : H ⧸ simsWeightSubgroup H d) = simsWeightProjection H d b
      rw [map_one, coe_one]
      exact ((QuotientGroup.eq_one_iff _).mpr hb).symm

/-- Every matched pair splits exactly as a pair matched one cut higher
with the same first component, followed by a right-only tail. -/
theorem simsMatched_exists_high_mul_rightOnly {i d : ℕ} (hid : i ≤ d)
    (e : simsWeightStrip G i d ≃* simsWeightStrip H i d)
    (E : simsWeightStrip G i (d + 1) ≃* simsWeightStrip H i (d + 1))
    (hsub : simsWeightMatchedAtCut E ≤ simsWeightMatchedAtCut e)
    (v : simsWeightMatchedAtCut e) :
    ∃ (u : simsWeightMatchedAtCut E) (t : simsWeightSubgroup H d),
      (u : G × H).1 = (v : G × H).1 ∧ (v : G × H) = (u : G × H) * (1, (t : H)) := by
  obtain ⟨u, hu⟩ := simsWeightMatchedAtCut_first_surjective E (simsWeightMatchedAtCut_first e v)
  have hfst : (u : G × H).1 = (v : G × H).1 := congrArg Subtype.val hu
  let t := (u : G × H).2⁻¹ * (v : G × H).2
  have hright : (u : G × H)⁻¹ * (v : G × H) = (1, t) := by
    apply Prod.ext
    · change (u : G × H).1⁻¹ * (v : G × H).1 = 1
      rw [hfst, inv_mul_cancel]
    · rfl
  have ht : t ∈ simsWeightSubgroup H d := (simsMatched_rightOnly_iff hid e t).mp
    (hright ▸ (simsWeightMatchedAtCut e).mul_mem
      ((simsWeightMatchedAtCut e).inv_mem (hsub u.property)) v.property)
  refine ⟨u, ⟨t, ht⟩, hfst, ?_⟩
  change (v : G × H) = (u : G × H) * (1, t)
  rw [← hright, mul_inv_cancel_left]

/-- High matched representatives of a common leading class differ by
one full step of the low matched filtration. -/
theorem simsMatched_high_div_mem_next {i d : ℕ} (hd : i + 1 ≤ d)
    (E : simsWeightStrip G i d ≃* simsWeightStrip H i d)
    (f : simsWeightStrip G (i + 1) d ≃* simsWeightStrip H (i + 1) d)
    (h : E.toMonoidHom.comp (simsWeightStripTruncate G (Nat.le_succ i) (le_rfl : d ≤ d)) =
      (simsWeightStripTruncate H (Nat.le_succ i) (le_rfl : d ≤ d)).comp f.toMonoidHom)
    (u v : simsWeightMatchedAtCut E)
    (hlead : simsWeightProjection G (i + 1) (u : G × H).1 =
      simsWeightProjection G (i + 1) (v : G × H).1) :
    (u : G × H) / (v : G × H) ∈ simsWeightMatchedAtCut f := by
  apply simsWeightMatchedAtCut_mem_of_first_mem (Nat.le_succ i) hd E f h
    ((simsWeightMatchedAtCut E).div_mem u.property v.property)
  apply (QuotientGroup.eq_one_iff _).mp
  change simsWeightProjection G (i + 1) ((u : G × H).1 / (v : G × H).1) = 1
  rw [map_div, hlead, div_self']

/-- The concrete difference character on a right-only pair is its actual
image in the high strip. This supplies its value, beyond its zero test. -/
theorem simsCentralStripDifference_rightOnly {i ξ : ℕ}
    (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (E : simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1))
    (z : simsWeightMatchedPairs e) (hz : (z : G × H).1 = 1) :
    simsMatchedPairStripSnd e (i + ξ + 1) z / E (simsMatchedPairStripFst e (i + ξ + 1) z) =
      simsMatchedPairStripSnd e (i + ξ + 1) z := by
  have hf : simsMatchedPairStripFst e (i + ξ + 1) z = 1 := by
    apply Subtype.ext
    change simsWeightProjection G (i + ξ + 1) (z : G × H).1 = 1
    rw [hz, map_one]
  rw [hf, map_one, div_one]

section Defect

variable {i ξ : ℕ}
variable (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
variable (E : simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1))
variable (h : e.toMonoidHom.comp (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))) =
  (simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))).comp E.toMonoidHom)

/-- The same explicit difference homomorphism used in the bounded-row
decoder, retained so that its nonidentity values can also be evaluated. -/
def simsMatchedFirstDefect (hi : 0 < i) :
    simsWeightMatchedPairs e →* (simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))).ker :=
  let q := simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))
  let f₀ := E.toMonoidHom.comp (simsMatchedPairStripFst e (i + ξ + 1))
  let f₁ := simsMatchedPairStripSnd e (i + ξ + 1)
  simsCentralStripDifference (simsWeightStripTruncate_next_ker_le_center H (hi.trans_le (Nat.le_add_right _ _)))
    f₀ f₁ (simsCentralStripDifference_match_of_map q f₀ f₁ (simsMatchedPairNextCut_agrees_after_truncate e E h))

/-- All representatives matched at the higher cut have zero defect. -/
theorem simsMatchedFirstDefect_high (hi : 0 < i) (v : simsWeightMatchedPairs e)
    (hv : (v : G × H) ∈ simsWeightMatchedAtCut E) : simsMatchedFirstDefect e E h hi v = 1 := by
  obtain ⟨_, a, hf, hs⟩ := mem_simsMatchedPairs.mp hv
  have ha : simsMatchedPairStripFst e (i + ξ + 1) v = a := Subtype.ext hf.symm
  have hb : simsMatchedPairStripSnd e (i + ξ + 1) v = E a := Subtype.ext hs.symm
  apply Subtype.ext
  change simsMatchedPairStripSnd e (i + ξ + 1) v / E (simsMatchedPairStripFst e (i + ξ + 1) v) = 1
  rw [ha, hb, div_self']

theorem simsMatchedFirstDefect_eq_one_iff_high (hi : 0 < i) (v : simsWeightMatchedPairs e) :
    simsMatchedFirstDefect e E h hi v = 1 ↔ (v : G × H) ∈ simsWeightMatchedAtCut E := by
  refine ⟨?_, simsMatchedFirstDefect_high e E h hi v⟩
  intro hz
  have he := congrArg Subtype.val hz
  change simsMatchedPairStripSnd e (i + ξ + 1) v / E (simsMatchedPairStripFst e (i + ξ + 1) v) = 1 at he
  exact mem_simsMatchedPairs.mpr ⟨(mem_simsMatchedPairs.mp v.property).1,
    simsMatchedPairStripFst e (i + ξ + 1) v, rfl, congrArg Subtype.val (div_eq_one.mp he).symm⟩

/-- The joint kernel of the leading projection and the actual first
defect is precisely the next matched degree. -/
theorem simsMatchedFirstDefect_jointKer (hi : 0 < i)
    (f : simsWeightStrip G (i + 1) (i + ξ + 1) ≃* simsWeightStrip H (i + 1) (i + ξ + 1))
    (hf : simsWeightMatchedAtCut f ≤ simsWeightMatchedAtCut E)
    (hd : E.toMonoidHom.comp (simsWeightStripTruncate G (Nat.le_succ i) (le_rfl : i + ξ + 1 ≤ i + ξ + 1)) =
      (simsWeightStripTruncate H (Nat.le_succ i) (le_rfl : i + ξ + 1 ≤ i + ξ + 1)).comp f.toMonoidHom)
    (v : simsWeightMatchedPairs e) :
    simsWeightProjection G (i + 1) (v : G × H).1 = 1 ∧ simsMatchedFirstDefect e E h hi v = 1 ↔
      (v : G × H) ∈ simsWeightMatchedAtCut f := by
  constructor
  · rintro ⟨hlead, hzero⟩
    exact simsWeightMatchedAtCut_mem_of_first_mem (Nat.le_succ i) (by omega) E f hd
      ((simsMatchedFirstDefect_eq_one_iff_high e E h hi v).mp hzero)
      ((QuotientGroup.eq_one_iff _).mp hlead)
  · intro hv
    exact ⟨(QuotientGroup.eq_one_iff _).mpr (mem_simsMatchedPairs.mp hv).1.1,
      simsMatchedFirstDefect_high e E h hi v (hf hv)⟩

/-- On a right-only pair the discrepancy is exactly the right coordinate
in the ordinary quotient by the next lower-central term. -/
theorem simsMatchedFirstDefect_right (hi : 0 < i) (v : simsWeightMatchedPairs e)
    (hv : (v : G × H).1 = 1) :
    (((simsMatchedFirstDefect e E h hi v : simsWeightStrip H i (i + ξ + 1)) :
      H ⧸ simsWeightSubgroup H (i + ξ + 1))) = simsWeightProjection H (i + ξ + 1) (v : G × H).2 :=
  congrArg Subtype.val (simsCentralStripDifference_rightOnly e E v hv)

/-- The leading ordinary class and the shifted defect can be prescribed
independently. Together with the joint kernel this is the degreewise
coordinate isomorphism needed for a split additive extension. -/
theorem simsMatchedFirstDefect_jointSurjective (hi : 0 < i)
    (hsub : simsWeightMatchedAtCut E ≤ simsWeightMatchedPairs e)
    (x : simsWeightStrip G i (i + 1)) (a : simsWeightStrip H (i + ξ) (i + ξ + 1)) :
    ∃ v : simsWeightMatchedPairs e, simsMatchedPairStripFst e (i + 1) v = x ∧
      simsMatchedFirstDefect e E h hi v = simsWeightStripNextKernelEquiv H (Nat.le_add_right i ξ) a := by
  obtain ⟨g, hg⟩ := simsWeightStripMap_surjective G i (i + 1) x
  obtain ⟨w, hw⟩ := simsWeightMatchedAtCut_first_surjective E g
  obtain ⟨t, ht⟩ := simsWeightStripMap_surjective H (i + ξ) (i + ξ + 1) a
  let v : simsWeightMatchedPairs e := ⟨w, hsub w.property⟩
  let r : simsWeightMatchedPairs e := ⟨(1, (t : H)),
    (simsMatched_rightOnly_iff (Nat.le_add_right i ξ) e t).mpr t.property⟩
  have hlead : simsMatchedPairStripFst e (i + 1) v = x := by
    change simsWeightStripMap G i (i + 1) (simsWeightMatchedAtCut_first E w) = x
    rw [hw, hg]
  have hlead' : simsMatchedPairStripFst e (i + 1) r = 1 := Subtype.ext (map_one (simsWeightProjection G (i + 1)))
  have hdef : simsMatchedFirstDefect e E h hi r =
      simsWeightStripNextKernelEquiv H (Nat.le_add_right i ξ) a := by
    apply Subtype.ext
    apply Subtype.ext
    exact (simsMatchedFirstDefect_right e E h hi r rfl).trans
      ((congrArg Subtype.val ht).trans (simsWeightStripNextKernelEquiv_val H (Nat.le_add_right i ξ) a).symm)
  refine ⟨v * r, ?_, ?_⟩
  · rw [map_mul, hlead, hlead', mul_one]
  · rw [map_mul, simsMatchedFirstDefect_high e E h hi v w.property, hdef, one_mul]

/-- In particular the residual contribution in a split Hall-Witt term
is the ordinary adjoint bracket on the right. -/
theorem simsMatchedFirstDefect_right_bracket (hi : 0 < i) (v : simsWeightMatchedPairs e)
    (t : H) (z : G × H) (hv : (v : G × H) = ⁅((1 : G), t), z⁆) :
    (((simsMatchedFirstDefect e E h hi v : simsWeightStrip H i (i + ξ + 1)) :
      H ⧸ simsWeightSubgroup H (i + ξ + 1))) = simsWeightProjection H (i + ξ + 1) ⁅t, z.2⁆ := by
  have hfst : (v : G × H).1 = 1 := by
    rw [hv]
    change ⁅(1 : G), z.1⁆ = 1
    exact commutatorElement_one_left _
  exact (simsMatchedFirstDefect_right e E h hi v hfst).trans
    (congrArg (simsWeightProjection H (i + ξ + 1)) (congrArg Prod.snd hv))

end Defect

end Erdos1160.Higman
