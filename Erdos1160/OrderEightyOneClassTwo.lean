module

public import Erdos1160.OrderEightyOneAbelianLifts
public import Mathlib.GroupTheory.Commutator.Basic
import all Erdos1160.OrderEightyOneNonabelian
import Erdos1160.OrderEightyOneKernel
import Erdos1160.OrderEightyOneRankThree

/-!
# The derived subgroup of a class-two group of order eighty-one

The nonabelian quotient chart has a single derived generator when the ambient
group has class two. Factoring out this generator leaves an abelian quotient.
-/

@[expose] public section

namespace Erdos1160

open scoped commutatorElement

/-- The derived subgroup of a nonabelian class-two group of order eighty-one has order three. -/
theorem order_eighty_one_class_two_commutator_card {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (hnc : ¬ IsMulCommutative G)
    (hclass : commutator G ≤ Subgroup.center G) :
    Nat.card (commutator G) = 3 := by
  let cardD := Nat.card (commutator G)
  have hcard1 : cardD ≠ 1 := by
    intro hone
    have hne : commutator G ≠ ⊥ := fun hbot => hnc ((commutator_eq_bot_iff G).mp hbot)
    have hlt := ((commutator G).one_lt_card_iff_ne_bot).mpr hne
    exact (ne_of_gt hlt) hone
  suffices hdvd : cardD ∣ 3 from (Nat.dvd_prime Nat.prime_three |>.mp hdvd).resolve_left hcard1
  obtain ⟨K, hK, hKcentral⟩ := exists_central_order_three_of_card_eighty_one hG
  let : K.Normal := Subgroup.normal_of_le_center hKcentral
  by_cases hQ : IsMulCommutative (G ⧸ K)
  · rw [← hK]
    exact Subgroup.card_dvd_of_le (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ)
  obtain ⟨a, b, c, p, q, x, y, z, w, hrel, hword⟩ :=
    orderEightyOne_nonabelian_chart_exists K hG hK hKcentral
      (fun h => hQ ⟨⟨h⟩⟩)
  have hzcomm : z = ⁅y⁻¹, x⁻¹⁆ := by
    apply mul_left_cancel (a := x * y)
    rw [← hrel.yx]
    simp [commutatorElement_def, mul_assoc]
  have hzcenter : z ∈ Subgroup.center G := hclass (by
    rw [hzcomm]
    exact Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤)
      (Subgroup.mem_top _) (Subgroup.mem_top _))
  let Z := Subgroup.zpowers z
  let : Z.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzcenter)
  let π := QuotientGroup.mk' Z
  have hπ := QuotientGroup.mk'_surjective Z
  have hπz : π z = 1 := by
    change z ∈ π.ker
    rw [show π.ker = Z from QuotientGroup.ker_mk' Z]
    exact Subgroup.mem_zpowers z
  have hxy : Commute (π x) (π y) := by
    change π x * π y = π y * π x
    simpa only [map_mul, hπz, mul_one] using (congrArg π hrel.yx).symm
  have hw (t : G ⧸ Z) : Commute (π w) t := by
    obtain ⟨s, rfl⟩ := hπ t
    exact (hrel.central s).map π
  have hrepr (t : G ⧸ Z) : ∃ i j k : ℕ, t = π x ^ i * π y ^ j * π w ^ k := by
    obtain ⟨u, hu⟩ := hπ t
    obtain ⟨⟨i, j, l, k⟩, rfl⟩ := hword.surjective u
    refine ⟨i, j, k, ?_⟩
    change π (orderEightyOneWord x y z w (i, j, l, k)) = t at hu
    rw [← hu]
    simp only [orderEightyOneWord, map_mul, map_pow, hπz, one_pow, mul_one]
  have hcomm : IsMulCommutative (G ⧸ Z) := by
    constructor
    constructor
    intro t u
    obtain ⟨i, j, k, rfl⟩ := hrepr t
    obtain ⟨l, m, n, rfl⟩ := hrepr u
    have hbase : Commute (π x ^ i * π y ^ j) (π x ^ l * π y ^ m) :=
      (((Commute.refl _).pow_pow i l).mul_right (hxy.pow_pow i m)).mul_left
        ((hxy.symm.pow_pow j l).mul_right ((Commute.refl _).pow_pow j m))
    exact (hbase.mul_right (((hw _).pow_left n).symm)).mul_left ((hw _).pow_left k)
  have hle : commutator G ≤ Z := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm
  refine (Subgroup.card_dvd_of_le hle).trans ?_
  rw [show Nat.card Z = orderOf z from Nat.card_zpowers z]
  exact orderOf_dvd_of_pow_eq_one hrel.zCube

private theorem isMulCommutative_of_zero_swap_chart {G : Type} [Group G]
    {m n p : ℕ} {a b c : Fin 3} (h : Order81CentralChart G m n p a b c 0 0 0) :
    IsMulCommutative G := by
  obtain ⟨x, y, w, z, hz, _, _, _, _, hyx, hwx, hwy, hbij⟩ := h
  have hxy : Commute x y := by
    change x * y = y * x
    simpa only [Fin.val_zero, pow_zero, one_mul] using hyx.symm
  have hxw : Commute x w := by
    change x * w = w * x
    simpa only [Fin.val_zero, pow_zero, one_mul] using hwx.symm
  have hyw : Commute y w := by
    change y * w = w * y
    simpa only [Fin.val_zero, pow_zero, one_mul] using hwy.symm
  constructor
  constructor
  intro t u
  obtain ⟨⟨i, j, k, l⟩, rfl⟩ := hbij.surjective t
  obtain ⟨⟨i', j', k', l'⟩, rfl⟩ := hbij.surjective u
  have hxy' : Commute (x ^ (i : ℕ) * y ^ (j : ℕ)) (x ^ (i' : ℕ) * y ^ (j' : ℕ)) :=
    (((Commute.refl _).pow_pow _ _).mul_right (hxy.pow_pow _ _)).mul_left
      ((hxy.symm.pow_pow _ _).mul_right ((Commute.refl _).pow_pow _ _))
  have hxyz : Commute (x ^ (i : ℕ) * y ^ (j : ℕ) * w ^ (k : ℕ))
      (x ^ (i' : ℕ) * y ^ (j' : ℕ) * w ^ (k' : ℕ)) :=
    (hxy'.mul_right ((hxw.pow_pow _ _).mul_left (hyw.pow_pow _ _))).mul_left
      (((hxw.symm.pow_pow _ _).mul_right (hyw.symm.pow_pow _ _)).mul_right
        ((Commute.refl _).pow_pow _ _))
  exact (hxyz.mul_right ((hz _).pow_left _).symm).mul_left ((hz _).pow_left _)

/-- Nonabelian class-two groups of order eighty-one have a mixed chart with a
nonzero commutator coordinate or an elementary chart with a normalized commutator. -/
theorem order_eighty_one_class_two_chart_exists {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (hnc : ¬ IsMulCommutative G)
    (hclass : commutator G ≤ Subgroup.center G) :
    (∃ a b d : Fin 3, d ≠ 0 ∧ Order81CentralChart G 9 3 1 a b 0 d 0 0) ∨
      (∃ a b c e f : Fin 3, Order81CentralChart G 3 3 3 a b c 1 e f) := by
  have hK := order_eighty_one_class_two_commutator_card hG hnc hclass
  let K := commutator G
  have hab : IsMulCommutative (G ⧸ K) := inferInstance
  rcases order81_abelian_quotient_chart_exists K hG hK hclass hab.is_comm.comm with
    ⟨a, ha⟩ | ⟨a, b, d, hd⟩ | ⟨z, π, hz, hord, hπ, hker⟩
  · exact (hnc (isMulCommutative_of_zero_swap_chart ha)).elim
  · refine Or.inl ⟨a, b, d, ?_, hd⟩
    rintro rfl
    exact hnc (isMulCommutative_of_zero_swap_chart hd)
  · rcases order81_elementary_quotient_chart_exists hG z π hz hord hπ hker with
      ⟨a, b, c, h⟩ | ⟨a, b, c, e, f, h⟩
    · exact (hnc (isMulCommutative_of_zero_swap_chart h)).elim
    · exact Or.inr ⟨a, b, c, e, f, h⟩

/-- info: 'Erdos1160.order_eighty_one_class_two_commutator_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_eighty_one_class_two_commutator_card

/-- info: 'Erdos1160.order_eighty_one_class_two_chart_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_eighty_one_class_two_chart_exists

end Erdos1160
