module

public import Erdos1160.ElementaryFrattiniSixteenDeviation
import Erdos1160.SingleActiveExtension

/-!
# Spanning by squares in the elementary Frattini kernel

The square coefficients span the binary Frattini kernel and obey the
fixed-point and deviation constraints for every lift.
-/

@[expose] public section

namespace Erdos1160

open GroupExtension Subgroup

private theorem deviation_of_coefficient (a : MulAut ElementaryFrattiniSixteenKernel)
    (b : ElementaryFrattiniSixteenKernel) :
    elementarySixteenDeviation a b.toAdd = (a b * b⁻¹).toAdd := by
  change elementarySixteenLinearAction a b.toAdd - b.toAdd = (a b).toAdd + (-b.toAdd)
  rw [elementarySixteenLinearAction_apply]
  exact sub_eq_add_neg _ _

private theorem elementary_sixteen_sq (b : ElementaryFrattiniSixteenKernel) : b ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • b.toAdd) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- The coordinates of all squares span the elementary Frattini kernel. -/
theorem elementary_frattini_sixteen_square_data {P Q : Type*}
    [Group P] [Finite P] [CommGroup Q] (hP : IsPGroup 2 P)
    (S : GroupExtension ElementaryFrattiniSixteenKernel P Q) (hΦ : S.inl.range = frattini P)
    (hQ : ∀ q : Q, q ^ 2 = 1) :
    ∃ s : P → ElementaryFrattiniSixteenSpace,
      Submodule.span (ZMod 2) (Set.range s) = ⊤ ∧
      (∀ x : P, elementarySixteenDeviation (S.conjAct x) (s x) = 0) ∧
      ∀ x y : P, elementarySixteenDeviation (S.conjAct y) (s x) ∈
        LinearMap.range (elementarySixteenDeviation (S.conjAct x)) := by
  classical
  have hsq (x : P) : ∃ b : ElementaryFrattiniSixteenKernel, S.inl b = x ^ 2 := by
    have hx : x ^ 2 ∈ S.rightHom.ker :=
      MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (hQ (S.rightHom x)))
    exact MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  choose b hb using hsq
  let s (x : P) := (b x).toAdd
  let U := Submodule.span (ZMod 2) (Set.range s)
  have hconj (x y : P) : elementarySixteenLinearAction (S.conjAct x) (s y) =
      s (MulAut.conj x y) := by
    change (S.conjAct x (b y)).toAdd = (b (MulAut.conj x y)).toAdd
    apply congrArg (fun q : ElementaryFrattiniSixteenKernel => q.toAdd)
    apply S.inl_injective
    have h := S.inl_conjAct_comm (e := x) (n := b y)
    change S.inl (S.conjAct x (b y)) = MulAut.conj x (S.inl (b y)) at h
    rw [h, hb y, map_pow, hb]
  have hU (x : P) : U ≤ U.comap (elementarySixteenLinearAction (S.conjAct x)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change elementarySixteenLinearAction (S.conjAct x) (s y) ∈ U
    rw [hconj]
    exact Submodule.subset_span ⟨_, rfl⟩
  let K := U.toAddSubgroup.toSubgroup.map S.inl
  let : K.Normal := ⟨fun _ h x => by
    obtain ⟨c, hc, rfl⟩ := h
    rw [← S.inl_conjAct_comm]
    exact mem_map_of_mem S.inl (hU x hc)⟩
  have hsquare (x : P) : x ^ 2 ∈ K := by
    rw [← hb x]
    have h : s x ∈ U := Submodule.subset_span ⟨x, rfl⟩
    exact mem_map_of_mem S.inl (show b x ∈ U.toAddSubgroup.toSubgroup from h)
  have htop : U = ⊤ := by
    apply top_unique
    intro z _
    have hincl := frattini_le_normal_of_squares_mem hP K hsquare
    rw [← hΦ] at hincl
    let a : ElementaryFrattiniSixteenKernel := Multiplicative.ofAdd z
    obtain ⟨c, hc, he⟩ := hincl (show S.inl a ∈ S.inl.range from ⟨a, rfl⟩)
    have h : c.toAdd = z := congrArg Multiplicative.toAdd (S.inl_injective he)
    change c.toAdd ∈ U at hc
    rw [← h]
    exact hc
  refine ⟨s, htop, ?_, ?_⟩
  · intro x
    change elementarySixteenDeviation (S.conjAct x) (b x).toAdd = 0
    rw [deviation_of_coefficient, fixed_square_of_active_lift S x (b x) (hb x).symm,
      mul_inv_cancel]
    rfl
  · intro x y
    obtain ⟨c, hc⟩ := elementary_extension_square_deviation S elementary_sixteen_sq x y (b x) (hb x).symm
    refine ⟨c.toAdd, ?_⟩
    change elementarySixteenDeviation (S.conjAct x) c.toAdd =
      elementarySixteenDeviation (S.conjAct y) (b x).toAdd
    rw [deviation_of_coefficient, deviation_of_coefficient, hc]

end Erdos1160

/-- info: 'Erdos1160.elementary_frattini_sixteen_square_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementary_frattini_sixteen_square_data
