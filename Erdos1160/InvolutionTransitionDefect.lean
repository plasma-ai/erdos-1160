module

public import Erdos1160.GroupExtensionCount
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Transition defects above a quotient involution

Two consecutive transitions by an involution lift multiply to the
conjugate of the square of the lift. A single transition on each coset
of the involution therefore determines both transitions on that coset.
-/

@[expose] public section

namespace Erdos1160

variable {N E E' Q : Type*} [Group N] [Group E] [Group E'] [Group Q]

/-- The two right transitions associated with a quotient involution are
determined by one transition and the involution lift's square. -/
theorem transition_defects_mul_of_square {S : GroupExtension N E Q}
    (s : S.Section) {x : E} {a : Q} (hx : S.rightHom x = a) (ha : a ^ 2 = 1)
    {v : N} (hv : S.inl v = x ^ 2) (u : Q) :
    s.kernelCoordinate (s u * x) * s.kernelCoordinate (s (u * a) * x) =
      S.conjAct (s u) v := by
  let c (b : Q) := s.kernelCoordinate (s b * x)
  have hstep (b : Q) : S.inl (c b) * s (b * a) = s b * x := by
    have h := s.coordinateEquiv.apply_symm_apply (s b * x)
    change S.inl (c b) * s (S.rightHom (s b * x)) = s b * x at h
    rwa [map_mul, s.rightHom_section, hx] at h
  have hnext : (u * a) * a = u := by rw [mul_assoc, ← pow_two, ha, mul_one]
  have hstep' := hstep (u * a)
  rw [hnext] at hstep'
  change c u * c (u * a) = S.conjAct (s u) v
  apply S.inl_injective
  rw [map_mul, GroupExtension.inl_conjAct_comm, hv]
  calc
    S.inl (c u) * S.inl (c (u * a)) =
        (S.inl (c u) * (S.inl (c (u * a)) * s u)) * (s u)⁻¹ := by group
    _ = ((S.inl (c u) * s (u * a)) * x) * (s u)⁻¹ := by
      rw [hstep', ← mul_assoc]
    _ = s u * x ^ 2 * (s u)⁻¹ := by simp [hstep, pow_two, mul_assoc]

/-- Matching the square of an involution lift, the section actions, and
the transition defects on coset representatives determines all the
involution's transition defects. -/
theorem transition_defects_eq_of_involution_coset_representatives [Finite Q]
    {S : GroupExtension N E Q} {T : GroupExtension N E' Q}
    (s : S.Section) (t : T.Section) {x : E} {y : E'} {a : Q}
    (hx : S.rightHom x = a) (hy : T.rightHom y = a) (ha : orderOf a = 2)
    {v : N} (hv : S.inl v = x ^ 2) (hw : T.inl v = y ^ 2)
    (hact : ∀ u, S.conjAct (s u) = T.conjAct (t u))
    (hrep : ∀ r : Q ⧸ Subgroup.zpowers a,
      s.kernelCoordinate (s (Quotient.out r) * x) =
        t.kernelCoordinate (t (Quotient.out r) * y)) :
    ∀ u, s.kernelCoordinate (s u * x) = t.kernelCoordinate (t u * y) := by
  classical
  intro u
  let r := (QuotientGroup.mk u : Q ⧸ Subgroup.zpowers a)
  let b := Quotient.out r
  have hmem : b⁻¹ * u ∈ Subgroup.zpowers a := QuotientGroup.eq.mp (Quotient.out_eq r)
  obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hmem)
  have hj2 := Finset.mem_range.mp hj
  rw [ha] at hj2
  have hcases : b⁻¹ * u = 1 ∨ b⁻¹ * u = a := by
    interval_cases j
    · exact Or.inl (by simpa only [pow_zero] using hju.symm)
    · exact Or.inr (by simpa only [pow_one] using hju.symm)
  rcases hcases with hb | hb
  · have hu : u = b := (inv_mul_eq_one.mp hb).symm
    rw [hu]
    exact hrep r
  · have hu : u = b * a := by
      calc
        u = b * (b⁻¹ * u) := by group
        _ = b * a := by rw [hb]
    have ha' : a ^ 2 = 1 := (orderOf_dvd_iff_pow_eq_one).mp (ha.symm ▸ dvd_rfl)
    have hs := transition_defects_mul_of_square s hx ha' hv b
    have ht := transition_defects_mul_of_square t hy ha' hw b
    have h : s.kernelCoordinate (s b * x) = t.kernelCoordinate (t b * y) := hrep r
    rw [h, hact b] at hs
    rw [hu]
    exact mul_left_cancel (hs.trans ht.symm)

end Erdos1160

/-- info: 'Erdos1160.transition_defects_eq_of_involution_coset_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.transition_defects_eq_of_involution_coset_representatives
