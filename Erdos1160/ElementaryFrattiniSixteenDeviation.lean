module

public import Erdos1160.ElementaryFrattiniSquareAction
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Erdos1160.SingleActiveExtension
import Mathlib.Tactic.Abel

/-!
# Products of action deviations in dimension four

Two commuting square-zero deviations with a nonzero product generate a
four-dimensional cyclic module. In that case every square lies in the
proper kernel of the product, which is impossible for a Frattini kernel.
-/

@[expose] public section

namespace Erdos1160

open GroupExtension Subgroup

/-- Binary coordinates for the elementary Frattini subgroup of order sixteen. -/
abbrev ElementaryFrattiniSixteenSpace := Fin 4 → ZMod 2

/-- Multiplicative form of the binary kernel of order sixteen. -/
abbrev ElementaryFrattiniSixteenKernel := Multiplicative ElementaryFrattiniSixteenSpace

/-- A multiplicative automorphism in binary linear coordinates. -/
def elementarySixteenLinearAction (a : MulAut ElementaryFrattiniSixteenKernel) :
    ElementaryFrattiniSixteenSpace →ₗ[ZMod 2] ElementaryFrattiniSixteenSpace :=
  (AddEquiv.toMultiplicative.symm a).toAddMonoidHom.toZModLinearMap 2

/-- The difference of the action and the identity in the binary coordinates. -/
def elementarySixteenDeviation (a : MulAut ElementaryFrattiniSixteenKernel) :
    ElementaryFrattiniSixteenSpace →ₗ[ZMod 2] ElementaryFrattiniSixteenSpace :=
  elementarySixteenLinearAction a - LinearMap.id

theorem elementarySixteenLinearAction_apply
    (a : MulAut ElementaryFrattiniSixteenKernel) (v : ElementaryFrattiniSixteenSpace) :
    elementarySixteenLinearAction a v = (a (Multiplicative.ofAdd v)).toAdd := rfl

theorem elementarySixteenDeviation_apply
    (a : MulAut ElementaryFrattiniSixteenKernel) (v : ElementaryFrattiniSixteenSpace) :
    elementarySixteenDeviation a v = elementarySixteenLinearAction a v + v := by
  ext i
  exact CharTwo.sub_eq_add _ _

private theorem linear_action_mul (a b : MulAut ElementaryFrattiniSixteenKernel)
    (v : ElementaryFrattiniSixteenSpace) :
    elementarySixteenLinearAction (a * b) v =
      elementarySixteenLinearAction a (elementarySixteenLinearAction b v) := rfl

private theorem linear_action_one (v : ElementaryFrattiniSixteenSpace) :
    elementarySixteenLinearAction 1 v = v := rfl

private theorem deviation_sq (a : MulAut ElementaryFrattiniSixteenKernel)
    (ha : a ^ 2 = 1) (v : ElementaryFrattiniSixteenSpace) :
    elementarySixteenDeviation a (elementarySixteenDeviation a v) = 0 := by
  simp only [elementarySixteenDeviation_apply, map_add]
  rw [← linear_action_mul, ← pow_two, ha, linear_action_one]
  calc
    _ = (v + v) + (elementarySixteenLinearAction a v + elementarySixteenLinearAction a v) := by abel
    _ = 0 := by
      ext i
      change (v i + v i) + (_ + _) = 0
      rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add]

private theorem commute_deviations (a b : MulAut ElementaryFrattiniSixteenKernel)
    (h : Commute a b) (v : ElementaryFrattiniSixteenSpace) :
    elementarySixteenDeviation a (elementarySixteenDeviation b v) =
      elementarySixteenDeviation b (elementarySixteenDeviation a v) := by
  simp only [elementarySixteenDeviation_apply, map_add]
  rw [← linear_action_mul a b, h.eq, linear_action_mul]
  abel

private theorem commute_linear_action_deviation (a b : MulAut ElementaryFrattiniSixteenKernel)
    (h : Commute a b) (v : ElementaryFrattiniSixteenSpace) :
    elementarySixteenLinearAction a (elementarySixteenDeviation b v) =
      elementarySixteenDeviation b (elementarySixteenLinearAction a v) := by
  simp only [elementarySixteenDeviation_apply, map_add]
  rw [← linear_action_mul a b, h.eq, linear_action_mul]

private theorem fixed_cyclic_vector_forces_identity
    (A B F : ElementaryFrattiniSixteenSpace →ₗ[ZMod 2] ElementaryFrattiniSixteenSpace)
    (hA : ∀ v, A (A v) = 0) (hB : ∀ v, B (B v) = 0) (hAB : ∀ v, A (B v) = B (A v))
    (hFA : ∀ v, F (A v) = A (F v)) (hFB : ∀ v, F (B v) = B (F v))
    (v : ElementaryFrattiniSixteenSpace) (hv : A (B v) ≠ 0) (hFv : F v = v) :
    ∀ w, F w = w := by
  let L : ElementaryFrattiniSixteenSpace →ₗ[ZMod 2] ElementaryFrattiniSixteenSpace :=
    (LinearMap.proj 0).smulRight v + (LinearMap.proj 1).smulRight (A v) +
      (LinearMap.proj 2).smulRight (B v) + (LinearMap.proj 3).smulRight (A (B v))
  have hL (z : ElementaryFrattiniSixteenSpace) :
      L z = z 0 • v + z 1 • A v + z 2 • B v + z 3 • A (B v) := rfl
  have hBA : B (A (B v)) = 0 := by rw [← hAB, hB, map_zero]
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    have hzero := LinearMap.mem_ker.mp hz
    have hb : z 0 • B v + z 1 • A (B v) = 0 := by
      have h := congrArg B hzero
      simpa only [hL, map_add, map_smul, ← hAB v, hB, hBA, smul_zero, add_zero, map_zero] using h
    have ha : z 0 • A v + z 2 • A (B v) = 0 := by
      have h := congrArg A hzero
      simpa only [hL, map_add, map_smul, hA, smul_zero, add_zero, map_zero] using h
    have h0 : z 0 = 0 := by
      have h := congrArg A hb
      have h' : z 0 • A (B v) = 0 := by
        simpa only [map_add, map_smul, hA, smul_zero, add_zero, map_zero] using h
      exact (smul_eq_zero.mp h').resolve_right hv
    have h1 : z 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hb
      exact (smul_eq_zero.mp hb).resolve_right hv
    have h2 : z 2 = 0 := by
      rw [h0, zero_smul, zero_add] at ha
      exact (smul_eq_zero.mp ha).resolve_right hv
    have h3 : z 3 = 0 := by
      rw [hL, h0, h1, h2, zero_smul, zero_add, zero_smul, zero_add, zero_smul, zero_add] at hzero
      exact (smul_eq_zero.mp hzero).resolve_right hv
    change z = 0
    funext i
    fin_cases i <;> assumption
  have hsurj := (LinearMap.injective_iff_surjective (f := L)).mp hinj
  intro w
  obtain ⟨z, rfl⟩ := hsurj w
  simp only [hL, map_add, map_smul, hFA, hFB, hFv]

section Extension

variable {P Q : Type*} [Group P] [CommGroup Q]
variable (S : GroupExtension ElementaryFrattiniSixteenKernel P Q)

private theorem extension_action_commute (x y : P) :
    Commute (S.conjAct x) (S.conjAct y) := by
  simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
  exact (Commute.all _ _).map S.quotientActionOfCommKernel

private theorem extension_action_sq (hQ : ∀ q : Q, q ^ 2 = 1) (x : P) :
    S.conjAct x ^ 2 = 1 := by
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
    ← map_pow, hQ, map_one]

private theorem kernel_square (b : ElementaryFrattiniSixteenKernel) : b ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • b.toAdd) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- For an elementary Frattini subgroup of order sixteen, all products of
two action deviations vanish. -/
theorem elementary_frattini_sixteen_deviation_product_zero [Finite P] (hP : IsPGroup 2 P)
    (hΦ : S.inl.range = frattini P) (hQ : ∀ q : Q, q ^ 2 = 1)
    (x y : P) (v : ElementaryFrattiniSixteenSpace) :
    elementarySixteenDeviation (S.conjAct x) (elementarySixteenDeviation (S.conjAct y) v) = 0 := by
  let A := elementarySixteenDeviation (S.conjAct x)
  let B := elementarySixteenDeviation (S.conjAct y)
  change A (B v) = 0
  by_contra hv
  have hA := deviation_sq (S.conjAct x) (extension_action_sq S hQ x)
  have hB := deviation_sq (S.conjAct y) (extension_action_sq S hQ y)
  have hAB := commute_deviations (S.conjAct x) (S.conjAct y) (extension_action_commute S x y)
  have hfix (z : P) (s : ElementaryFrattiniSixteenKernel)
      (hz : S.conjAct z ≠ 1) (hs : S.conjAct z s = s) : A (B s.toAdd) = 0 := by
    by_contra hn
    let F := elementarySixteenLinearAction (S.conjAct z)
    have hFA := commute_linear_action_deviation (S.conjAct z) (S.conjAct x)
      (extension_action_commute S z x)
    have hFB := commute_linear_action_deviation (S.conjAct z) (S.conjAct y)
      (extension_action_commute S z y)
    have hFs : F s.toAdd = s.toAdd := congrArg Multiplicative.toAdd hs
    have hall := fixed_cyclic_vector_forces_identity A B F hA hB hAB hFA hFB s.toAdd hn hFs
    apply hz
    apply MulEquiv.ext
    intro b
    exact Multiplicative.toAdd.injective (hall b.toAdd)
  have hx : S.conjAct x ≠ 1 := by
    intro hx
    apply hv
    change elementarySixteenDeviation (S.conjAct x) (B v) = 0
    rw [hx, elementarySixteenDeviation_apply, linear_action_one]
    ext i
    exact CharTwo.add_self_eq_zero _
  let W := (A.comp B).ker.toAddSubgroup.toSubgroup
  let K := W.map S.inl
  let : K.Normal := ⟨fun _ h z => by
    obtain ⟨b, hb, rfl⟩ := h
    rw [← S.inl_conjAct_comm]
    apply mem_map_of_mem
    change A (B b.toAdd) = 0 at hb
    change A (B (S.conjAct z b).toAdd) = 0
    let F := elementarySixteenLinearAction (S.conjAct z)
    change A (B (F b.toAdd)) = 0
    have hFA := commute_linear_action_deviation (S.conjAct z) (S.conjAct x)
      (extension_action_commute S z x)
    have hFB := commute_linear_action_deviation (S.conjAct z) (S.conjAct y)
      (extension_action_commute S z y)
    change ∀ w, F (A w) = A (F w) at hFA
    change ∀ w, F (B w) = B (F w) at hFB
    rw [← hFB, ← hFA, hb, map_zero]⟩
  have hsquare (z : P) : z ^ 2 ∈ K := by
    have hz : z ^ 2 ∈ S.rightHom.ker :=
      MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (hQ (S.rightHom z)))
    obtain ⟨s, hs⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hz)
    rw [← hs]
    apply mem_map_of_mem
    change A (B s.toAdd) = 0
    by_cases ht : S.conjAct z = 1
    · obtain ⟨b, hb⟩ := elementary_extension_square_deviation S kernel_square z x s hs.symm
      rw [ht, MulAut.one_apply, mul_inv_cancel] at hb
      exact hfix x s hx (mul_inv_eq_one.mp hb)
    · exact hfix z s ht (fixed_square_of_active_lift S z s hs.symm)
  have hincl := frattini_le_normal_of_squares_mem hP K hsquare
  rw [← hΦ] at hincl
  let b := Multiplicative.ofAdd v
  obtain ⟨c, hc, he⟩ := hincl (show S.inl b ∈ S.inl.range from ⟨b, rfl⟩)
  obtain rfl := S.inl_injective he
  exact hv hc

end Extension

end Erdos1160

/-- info: 'Erdos1160.elementary_frattini_sixteen_deviation_product_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementary_frattini_sixteen_deviation_product_zero
