module

public import Erdos1160.OrderEightyOneChart
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fin.VecNotation
import Erdos1160.ClassThreeRawMove
import Erdos1160.OrderEightyOneAbelianLifts
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Normalizing the order-eighty-one class-three charts

When either third-level commutator is nontrivial, the first generator has
central cube. Swapping the first two generators when needed and choosing a
new central generator puts the first third-level commutator in unit form.
-/

@[expose] public section

namespace Erdos1160

private theorem ternary_power_eq_one {G : Type*} [Group G] {w : G}
    (hw : orderOf w = 3) {i : Fin 3} (hi : w ^ (i : ℕ) = 1) : i = 0 := by
  have hd := orderOf_dvd_of_pow_eq_one hi
  rw [hw] at hd
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hd i.isLt)

private theorem chart_center_generator_order {G : Type*} [Group G] {a : Fin 2}
    {b c p q : Fin 3} {x y z w : G} (h : orderEightyOneChartRel a b c p q x y z w)
    (hword : Function.Injective (orderEightyOneWord x y z w)) : orderOf w = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime h.wCube
  intro hw
  have he : orderEightyOneWord x y z w (0, 0, 0, 1) =
      orderEightyOneWord x y z w (0, 0, 0, 0) := by simp [orderEightyOneWord, hw]
  have hc := congrArg (fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 => t.2.2.2) (hword he)
  exact (by decide : (1 : Fin 3) ≠ 0) hc

private theorem class_three_cube_coefficient {G : Type*} [Group G] {a : Fin 2}
    {b c p q : Fin 3} {x y z w : G} (h : orderEightyOneChartRel a b c p q x y z w)
    (hw : orderOf w = 3) (hnon : p ≠ 0 ∨ q ≠ 0) : a = 0 := by
  by_contra ha
  have ha' : a = 1 := by omega
  have hx3 : x ^ 3 = z * w ^ (b : ℕ) := by simpa [ha'] using h.xCube
  have hy : Commute (x ^ 3) y := by
    have he := classThreeSwapPowers h.central h.yx h.zx h.zy 3 1
    simp only [pow_one, Nat.mul_zero, Nat.add_zero, h.zCube, mul_one,
      show triangular 3 = 3 by rfl, show triangular 1 = 0 by rfl] at he
    rw [Nat.mul_comm (p : ℕ) 3, pow_mul w 3 (p : ℕ), h.wCube, one_pow, mul_one] at he
    exact he.symm
  have hz (t : G) (ht : Commute (x ^ 3) t) : Commute z t := by
    rw [hx3] at ht
    change z * w ^ (b : ℕ) * t = t * (z * w ^ (b : ℕ)) at ht
    rw [((h.central t).pow_left _).right_comm, ← mul_assoc] at ht
    exact mul_right_cancel ht
  have hp : w ^ (p : ℕ) = 1 := by
    have he := h.zx
    rw [(hz x ((Commute.refl x).pow_left 3)).eq] at he
    exact (mul_left_cancel (show x * z * 1 = x * z * w ^ (p : ℕ) by simpa using he)).symm
  have hq : w ^ (q : ℕ) = 1 := by
    have he := h.zy
    rw [(hz y hy).eq] at he
    exact (mul_left_cancel (show y * z * 1 = y * z * w ^ (q : ℕ) by simpa using he)).symm
  exact hnon.elim (fun h => h (ternary_power_eq_one hw hp))
    (fun h => h (ternary_power_eq_one hw hq))

private theorem chart_coordinates_generate {G : Type*} [Group G] {x y z w : G}
    (hword : Function.Surjective (orderEightyOneWord x y z w))
    (H : Subgroup G) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) (hw : w ∈ H) : H = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨⟨i, j, k, l⟩, rfl⟩ := hword t
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem hx _) (H.pow_mem hy _))
    (H.pow_mem hz _)) (H.pow_mem hw _)

private theorem rebase_class_three_chart {G : Type*} [Group G] [Finite G]
    {x y z w w' t : G} {b c : Fin 3} (hw : orderOf w = 3) (hw' : orderOf w' = 3)
    (hwp : w' ∈ Subgroup.zpowers w) (hcentral : ∀ s : G, Commute w' s)
    (hx3 : x ^ 3 = w ^ (b : ℕ)) (hy3 : y ^ 3 = w ^ (c : ℕ)) (hz3 : z ^ 3 = 1)
    (hyx : y * x = x * y * z) (hzx : z * x = x * z * w')
    (hzy : z * y = y * z * t) (ht : t ∈ Subgroup.zpowers w)
    (hgen : ∀ H : Subgroup G, x ∈ H → y ∈ H → z ∈ H → w ∈ H → H = ⊤) :
    ∃ b' c' q' : Fin 3, orderEightyOneChartRel 0 b' c' 1 q' x y z w' ∧
      Subgroup.closure (Set.range (![x, y] : Fin 2 → G)) = ⊤ := by
  have hp : Subgroup.zpowers w' = Subgroup.zpowers w :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hwp)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hw, hw'])
  have hrepr {s : G} (hs : s ∈ Subgroup.zpowers w) : ∃ i : Fin 3, w' ^ (i : ℕ) = s :=
    order81_exists_zpowers_three_word hw' (hp.symm ▸ hs)
  have hpow (i : ℕ) : w ^ i ∈ Subgroup.zpowers w :=
    (Subgroup.zpowers w).pow_mem (Subgroup.mem_zpowers w) i
  obtain ⟨b', hb'⟩ := hrepr (hpow (b : ℕ))
  obtain ⟨c', hc'⟩ := hrepr (hpow (c : ℕ))
  obtain ⟨q', hq'⟩ := hrepr ht
  have hw3 : w' ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hw'])
  refine ⟨b', c', q', ⟨hcentral, ?_, hy3.trans hc'.symm, hz3, hw3, hyx, ?_, ?_⟩, ?_⟩
  · simpa [hb'] using hx3
  · simpa using hzx
  · simpa [hq'] using hzy
  let H := Subgroup.closure (Set.range (![x, y] : Fin 2 → G))
  have hx : x ∈ H := Subgroup.subset_closure ⟨0, rfl⟩
  have hy : y ∈ H := Subgroup.subset_closure ⟨1, rfl⟩
  have hz : z ∈ H := by
    have he : z = (x * y)⁻¹ * (y * x) := by rw [hyx, inv_mul_cancel_left]
    rw [he]
    exact H.mul_mem (H.inv_mem (H.mul_mem hx hy)) (H.mul_mem hy hx)
  have hw'mem : w' ∈ H := by
    have he : w' = (x * z)⁻¹ * (z * x) := by rw [hzx, inv_mul_cancel_left]
    rw [he]
    exact H.mul_mem (H.inv_mem (H.mul_mem hx hz)) (H.mul_mem hz hx)
  have hwmem : w ∈ H := (Subgroup.zpowers_le.mpr hw'mem) (hp.symm ▸ Subgroup.mem_zpowers w)
  exact hgen H hx hy hz hwmem

/-- A chart with a nontrivial third-level commutator has a normalized
presentation chart in which the first two generators generate the full group. -/
theorem exists_orderEightyOne_classThree_normalized_chart {G : Type*} [Group G] [Finite G]
    {a : Fin 2} {b c p q : Fin 3} {x y z w : G}
    (h : orderEightyOneChartRel a b c p q x y z w)
    (hword : Function.Bijective (orderEightyOneWord x y z w)) (hnon : p ≠ 0 ∨ q ≠ 0) :
    ∃ (b' c' q' : Fin 3) (x' y' z' w' : G),
      orderEightyOneChartRel 0 b' c' 1 q' x' y' z' w' ∧
        Subgroup.closure (Set.range (![x', y'] : Fin 2 → G)) = ⊤ := by
  have hw := chart_center_generator_order h hword.injective
  have ha := class_three_cube_coefficient h hw hnon
  have hx3 : x ^ 3 = w ^ (b : ℕ) := by simpa [ha] using h.xCube
  have hpow (i : ℕ) : w ^ i ∈ Subgroup.zpowers w :=
    (Subgroup.zpowers w).pow_mem (Subgroup.mem_zpowers w) i
  have hpowOrder (i : Fin 3) (hi : i ≠ 0) : orderOf (w ^ (i : ℕ)) = 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime ?_ (fun he => hi (ternary_power_eq_one hw he))
    rw [← pow_mul, Nat.mul_comm, pow_mul, h.wCube, one_pow]
  by_cases hp : p = 0
  · have hq : q ≠ 0 := hnon.resolve_left (not_not_intro hp)
    have hyx : x * y = y * x * z⁻¹ := by rw [h.yx, mul_inv_cancel_right]
    have hz'y : z⁻¹ * y = y * z⁻¹ * (w ^ (q : ℕ))⁻¹ := by
      have he := congrArg (fun t => z⁻¹ * t * (w ^ (q : ℕ))⁻¹ * z⁻¹) h.zy
      simp only [← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right] at he
      rw [((h.central z).pow_left (q : ℕ)).inv_left.inv_right.right_comm] at he
      exact he.symm
    have hzx : Commute z x := by
      change z * x = x * z
      simpa [hp] using h.zx
    have hz'x : z⁻¹ * x = x * z⁻¹ * 1 := by simpa using hzx.inv_left.eq
    have hz3 : z⁻¹ ^ 3 = 1 := by rw [inv_pow, h.zCube, inv_one]
    have hw' : orderOf ((w ^ (q : ℕ))⁻¹) = 3 := by rw [orderOf_inv, hpowOrder q hq]
    obtain ⟨b', c', q', h', hgen⟩ := rebase_class_three_chart hw hw'
      ((Subgroup.zpowers w).inv_mem (hpow _)) (fun s => ((h.central s).pow_left _).inv_left)
      h.yCube hx3 hz3 hyx hz'y hz'x (one_mem _) (fun H hy hx hz hw =>
        chart_coordinates_generate hword.surjective H hx hy (H.inv_mem_iff.mp hz) hw)
    exact ⟨b', c', q', y, x, z⁻¹, (w ^ (q : ℕ))⁻¹, h', hgen⟩
  · obtain ⟨b', c', q', h', hgen⟩ := rebase_class_three_chart hw (hpowOrder p hp)
      (hpow _) (fun s => (h.central s).pow_left _) hx3 h.yCube h.zCube h.yx h.zx h.zy
      (hpow _) (chart_coordinates_generate hword.surjective)
    exact ⟨b', c', q', x, y, z, w ^ (p : ℕ), h', hgen⟩

end Erdos1160

/-- info: 'Erdos1160.exists_orderEightyOne_classThree_normalized_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_orderEightyOne_classThree_normalized_chart
