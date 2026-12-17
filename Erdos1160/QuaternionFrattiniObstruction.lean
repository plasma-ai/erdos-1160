module

public import Erdos1160.FrattiniQuotientStructure
public import Erdos1160.QuaternionEightCount
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The quaternion Frattini obstruction for an inner conjugation image

The inner automorphisms of the quaternion group have exponent two. If
ambient conjugation on a quaternion Frattini subgroup is inner, it factors
through the elementary abelian Frattini quotient and forces the Frattini
subgroup to be abelian.
-/

@[expose] public section

namespace Erdos1160

/-- Every quaternion square is central. -/
theorem quaternion_eight_square_mem_center (q : QuaternionGroup 2) :
    q ^ 2 ∈ Subgroup.center (QuaternionGroup 2) := by
  rw [Subgroup.mem_center_iff]
  exact (by decide +kernel : ∀ a b : QuaternionGroup 2, b * a ^ 2 = a ^ 2 * b) q

private theorem quaternion_eight_conjugation_twice :
    ∀ a b : QuaternionGroup 2, a * (a * b * a⁻¹) * a⁻¹ = b := by
  decide +kernel

private theorem commute_of_square_one {A : Type*} [Group A] {a b : A}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hab : (a * b) ^ 2 = 1) : Commute a b := by
  have hinv (x : A) (hx : x ^ 2 = 1) : x⁻¹ = x :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hx)
  change a * b = b * a
  rw [← hinv (a * b) hab, mul_inv_rev, hinv b hb, hinv a ha]

/-- A finite 2-group cannot have quaternion Frattini subgroup if its
conjugation action on that subgroup consists of inner automorphisms. -/
theorem frattini_not_quaternion_of_conjugation_inner {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G)
    (hinner : ∀ g : G, MulAut.conjNormal (H := frattini G) g ∈
      (MulAut.conj (G := frattini G)).range) :
    ¬ Nonempty (QuaternionGroup 2 ≃* frattini G) := by
  rintro ⟨e⟩
  let f : G →* MulAut (frattini G) := MulAut.conjNormal
  have hsq (g : G) : f g ^ 2 = 1 := by
    obtain ⟨a, ha⟩ := hinner g
    change MulAut.conj a = f g at ha
    rw [← ha]
    apply MulEquiv.ext
    intro b
    simp only [pow_two, MulAut.mul_apply, MulAut.conj_apply, MulAut.one_apply]
    apply e.symm.injective
    simpa only [map_mul, map_inv] using
      quaternion_eight_conjugation_twice (e.symm a) (e.symm b)
  have hcomm (g h : G) : Commute (f g) (f h) :=
    commute_of_square_one (hsq g) (hsq h) (by rw [← map_mul, hsq])
  have hker : frattini G ≤ f.ker := by
    intro g hg
    apply exponentTwoLayer_top_le_ker f hcomm hsq
    rwa [exponentTwoLayer_top_eq_frattini hG]
  let a : QuaternionGroup 2 := .a 1
  let b : QuaternionGroup 2 := .xa 0
  have hal : f (e a : G) = 1 := MonoidHom.mem_ker.mp (hker (e a).property)
  have he := DFunLike.congr_fun hal (e b)
  have he' : (e a) * (e b) * (e a)⁻¹ = e b := by
    apply Subtype.ext
    exact congrArg Subtype.val he
  have hab : a * b * a⁻¹ = b := e.injective (by simpa only [map_mul, map_inv] using he')
  exact (by decide +kernel : a * b * a⁻¹ ≠ b) hab

end Erdos1160

/-- info: 'Erdos1160.frattini_not_quaternion_of_conjugation_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_not_quaternion_of_conjugation_inner
