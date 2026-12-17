module

public import Erdos1160.OrderEightyOneClassThreePresentation
public import Mathlib.GroupTheory.Commutator.Basic
import all Erdos1160.OrderEightyOneNonabelian
import Erdos1160.OrderEightyOneClassThreeNormalize
import Erdos1160.OrderEightyOneKernel

/-!
# The order-eighty-one groups with noncentral commutator subgroup

A central quotient of order twenty-seven has a nonabelian chart. Its two
third-level commutator coefficients cannot both vanish, so the normalized
chart gives a presentation selected from twenty-seven possibilities.
-/

@[expose] public section

namespace Erdos1160

private theorem commutator_le_of_commutative_quotient {G : Type*} [Group G]
    (K : Subgroup G) [K.Normal] (h : ∀ a b : G ⧸ K, a * b = b * a) :
    commutator G ≤ K := by
  change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ K
  refine Subgroup.commutator_le.mpr (fun a _ b _ => ?_)
  rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  exact h _ _

private theorem commutator_le_center_of_zero_chart {G : Type*} [Group G]
    {a : Fin 2} {b c : Fin 3} {x y z w : G} (h : orderEightyOneChartRel a b c 0 0 x y z w)
    (hword : Function.Surjective (orderEightyOneWord x y z w)) :
    commutator G ≤ Subgroup.center G := by
  have hzx : Commute z x := by
    change z * x = x * z
    simpa using h.zx
  have hzy : Commute z y := by
    change z * y = y * z
    simpa using h.zy
  have hz : z ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨⟨i, j, k, l⟩, rfl⟩ := hword t
    have hxy := (hzx.pow_right (i : ℕ)).mul_right (hzy.pow_right (j : ℕ))
    have hxyz := hxy.mul_right ((Commute.refl z).pow_right (k : ℕ))
    exact (hxyz.mul_right ((h.central z).symm.pow_right (l : ℕ))).eq.symm
  have hw : w ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (fun t => (h.central t).eq.symm)
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hzπ : π z = 1 := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hz
  have hwπ : π w = 1 := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hw
  have hxy : Commute (π x) (π y) := by
    change π x * π y = π y * π x
    rw [← map_mul, ← map_mul, h.yx, map_mul π (x * y) z, hzπ, mul_one]
  apply commutator_le_of_commutative_quotient
  intro u v
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) u
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) v
  obtain ⟨⟨i, j, k, l⟩, rfl⟩ := hword s
  obtain ⟨⟨i', j', k', l'⟩, rfl⟩ := hword t
  change Commute (π (orderEightyOneWord x y z w (i, j, k, l)))
    (π (orderEightyOneWord x y z w (i', j', k', l')))
  simp only [orderEightyOneWord, map_mul, map_pow, hzπ, hwπ, one_pow, mul_one]
  exact ((Commute.pow_pow_self (π x) _ _).mul_right (hxy.pow_pow _ _)).mul_left
    ((hxy.symm.pow_pow _ _).mul_right (Commute.pow_pow_self (π y) _ _))

/-- An order-eighty-one group with noncentral commutator subgroup has a
presentation from the normalized family. -/
theorem exists_orderEightyOne_classThree_presentation {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (hnon : ¬ commutator G ≤ Subgroup.center G) :
    ∃ k : Fin 3 × Fin 3 × Fin 3, ∃ π : FreeGroup (Fin 2) →* G, Function.Surjective π ∧
      π.ker = Subgroup.normalClosure (Set.range (orderEightyOneClassThreeRelators k)) := by
  obtain ⟨K, hK, hcentral⟩ := exists_central_order_three_of_card_eighty_one hG
  let : K.Normal := Subgroup.normal_of_le_center hcentral
  have hnonabelian : ¬ ∀ x y : G ⧸ K, x * y = y * x :=
    fun hab => hnon ((commutator_le_of_commutative_quotient K hab).trans hcentral)
  obtain ⟨a, b, c, p, q, x, y, z, w, h, hword⟩ :=
    orderEightyOne_nonabelian_chart_exists K hG hK hcentral hnonabelian
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! he
    obtain ⟨rfl, rfl⟩ := he
    exact hnon (commutator_le_center_of_zero_chart h hword.surjective)
  obtain ⟨b', c', q', x', y', z', w', h', hgen⟩ :=
    exists_orderEightyOne_classThree_normalized_chart h hword hpq
  exact ⟨(b', c', q'), orderEightyOne_classThree_presentation hG h' hgen⟩

/-- The twenty-seven finite presented groups cover the order-eighty-one groups
whose commutator subgroup is noncentral. -/
theorem exists_orderEightyOne_classThree_model {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (hnon : ¬ commutator G ≤ Subgroup.center G) :
    ∃ k : Fin 3 × Fin 3 × Fin 3, Nonempty (G ≃* OrderEightyOneClassThreeModel k) := by
  obtain ⟨k, π, hπ, hker⟩ := exists_orderEightyOne_classThree_presentation hG hnon
  exact ⟨k, ⟨(QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_orderEightyOne_classThree_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_orderEightyOne_classThree_model
