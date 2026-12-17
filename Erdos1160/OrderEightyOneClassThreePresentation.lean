module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Erdos1160.OrderEightyOneChart
import all Erdos1160.OrderEightyOneChart
import Erdos1160.ClassThreeRawMove
import Mathlib.Data.Set.Finite.Range
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.FinCases

/-!
# Presentations for the class-three order-eighty-one charts

The two original generators determine their two successive commutators. Five
relations force every word to have a representative with four ternary coordinates.
-/

@[expose] public section

namespace Erdos1160

private abbrev Free := FreeGroup (Fin 2)

private abbrev X : Free := FreeGroup.of 0
private abbrev Y : Free := FreeGroup.of 1
private abbrev Z : Free := (X * Y)⁻¹ * (Y * X)
private abbrev W : Free := (X * Z)⁻¹ * (Z * X)

/-- The five relations of a normalized two-generator class-three chart. -/
def orderEightyOneClassThreeRelators (k : Fin 3 × Fin 3 × Fin 3) :
    Fin 5 → FreeGroup (Fin 2) :=
  let X : FreeGroup (Fin 2) := FreeGroup.of 0
  let Y : FreeGroup (Fin 2) := FreeGroup.of 1
  let Z := (X * Y)⁻¹ * (Y * X)
  let W := (X * Z)⁻¹ * (Z * X)
  ![X ^ 3 * (W ^ (k.1 : ℕ))⁻¹, Y ^ 3 * (W ^ (k.2.1 : ℕ))⁻¹,
    (Z * Y) * (Y * Z * W ^ (k.2.2 : ℕ))⁻¹, (W * X) * (X * W)⁻¹,
    (W * Y) * (Y * W)⁻¹]

/-- The presented group associated to the three remaining coefficients. -/
abbrev OrderEightyOneClassThreeModel (k : Fin 3 × Fin 3 × Fin 3) :=
  PresentedGroup (Set.range (orderEightyOneClassThreeRelators k))

private theorem word_range_subgroup {G : Type*} [Group G] {a : Fin 2} {b c p q : Fin 3}
    {x y z w : G} (h : orderEightyOneChartRel a b c p q x y z w) :
    ∃ H : Subgroup G, (H : Set G) = Set.range (orderEightyOneWord x y z w) := by
  let M : Submonoid G :=
    { carrier := Set.range (orderEightyOneWord x y z w)
      one_mem' := ⟨(0, 0, 0, 0), by simp [orderEightyOneWord]⟩
      mul_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨_, (word_product h u v).symm⟩ }
  let : Finite M := (Set.finite_range (orderEightyOneWord x y z w)).to_subtype
  refine ⟨{ M with inv_mem' := ?_ }, rfl⟩
  intro t ht
  let s : M := ⟨t, ht⟩
  have hinj : Function.Injective (fun u : M => s * u) := fun a b h =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective hinj (1 : M)
  have hu' : t * (u : G) = 1 := congrArg Subtype.val hu
  rw [← eq_inv_of_mul_eq_one_right hu']
  exact u.property

private theorem presented_chart (k : Fin 3 × Fin 3 × Fin 3) :
    let π := PresentedGroup.mk (Set.range (orderEightyOneClassThreeRelators k))
    orderEightyOneChartRel 0 k.1 k.2.1 1 k.2.2 (π X) (π Y) (π Z) (π W) := by
  let r := Set.range (orderEightyOneClassThreeRelators k)
  let π := PresentedGroup.mk r
  let x := π X
  let y := π Y
  let z := π Z
  let w := π W
  change orderEightyOneChartRel 0 k.1 k.2.1 1 k.2.2 x y z w
  have hx3 : x ^ 3 = w ^ (k.1 : ℕ) := by
    have he : π (X ^ 3) = π (W ^ (k.1 : ℕ)) :=
      PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_range_self (0 : Fin 5))
    simpa only [map_pow] using he
  have hy3 : y ^ 3 = w ^ (k.2.1 : ℕ) := by
    have he : π (Y ^ 3) = π (W ^ (k.2.1 : ℕ)) :=
      PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_range_self (1 : Fin 5))
    simpa only [map_pow] using he
  have hzy : z * y = y * z * w ^ (k.2.2 : ℕ) := by
    have he : π (Z * Y) = π ((Y * Z) * W ^ (k.2.2 : ℕ)) :=
      PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_range_self (2 : Fin 5))
    rw [map_mul π Z Y, map_mul π (Y * Z), map_mul π Y Z, map_pow] at he
    exact he
  have hwx : w * x = x * w := by
    have he : π (W * X) = π (X * W) :=
      PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_range_self (3 : Fin 5))
    rw [map_mul π W X, map_mul π X W] at he
    exact he
  have hwy : w * y = y * w := by
    have he : π (W * Y) = π (Y * W) :=
      PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_range_self (4 : Fin 5))
    rw [map_mul π W Y, map_mul π Y W] at he
    exact he
  have hw (t : PresentedGroup r) : Commute w t := by
    apply Eq.symm
    apply Subgroup.mem_centralizer_singleton_iff.mp
    refine PresentedGroup.generated_by r (Subgroup.centralizer {w}) (fun i => ?_) t
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    fin_cases i
    · exact hwx.symm
    · exact hwy.symm
  have hyx : y * x = x * y * z := by
    change π Y * π X = π X * π Y * π Z
    rw [show π Z = (π X * π Y)⁻¹ * (π Y * π X) by simp only [map_mul, map_inv],
      mul_inv_cancel_left]
  have hzx : z * x = x * z * w := by
    change π Z * π X = π X * π Z * π W
    rw [show π W = (π X * π Z)⁻¹ * (π Z * π X) by simp only [map_mul, map_inv],
      mul_inv_cancel_left]
  have hzx' : z * x = x * z * w ^ (1 : ℕ) := by simpa only [pow_one] using hzx
  have hw3 : w ^ 3 = 1 := by
    have h := centralSwapPowers hw hzx' 3 1
    simp only [pow_one, Nat.one_mul, Nat.mul_one] at h
    rw [show z * x ^ 3 = x ^ 3 * z by rw [hx3]; exact ((hw z).pow_left _).eq.symm] at h
    exact (mul_left_cancel (show x ^ 3 * z * 1 = x ^ 3 * z * w ^ 3 by simpa using h)).symm
  have hz3 := classThreeCommutatorCube hw hyx hzx' hzy hw3
    (hy3 ▸ (hw x).pow_left (k.2.1 : ℕ))
  exact ⟨hw, by simpa using hx3, hy3, hz3, hw3, hyx, by simpa using hzx, hzy⟩

private theorem presented_word_surjective (k : Fin 3 × Fin 3 × Fin 3) :
    let π := PresentedGroup.mk (Set.range (orderEightyOneClassThreeRelators k))
    Function.Surjective (orderEightyOneWord (π X) (π Y) (π Z) (π W)) := by
  let r := Set.range (orderEightyOneClassThreeRelators k)
  let π := PresentedGroup.mk r
  change Function.Surjective (orderEightyOneWord (π X) (π Y) (π Z) (π W))
  obtain ⟨H, hH⟩ := word_range_subgroup (presented_chart k)
  have hgen (i : Fin 2) : (PresentedGroup.of i : PresentedGroup r) ∈ H := by
    change (PresentedGroup.of i : PresentedGroup r) ∈ (H : Set (PresentedGroup r))
    rw [hH]
    fin_cases i
    · exact ⟨(1, 0, 0, 0), by simp [orderEightyOneWord, PresentedGroup.of, r]⟩
    · exact ⟨(0, 1, 0, 0), by simp [orderEightyOneWord, PresentedGroup.of, r]⟩
  intro t
  have ht : t ∈ (H : Set _) := PresentedGroup.generated_by r H hgen t
  rw [hH] at ht
  exact ht

instance (k : Fin 3 × Fin 3 × Fin 3) : Finite (OrderEightyOneClassThreeModel k) :=
  Finite.of_surjective _ (presented_word_surjective k)

/-- The five relations admit at most eighty-one distinct group elements. -/
theorem orderEightyOneClassThreeModel_card_le (k : Fin 3 × Fin 3 × Fin 3) :
    Nat.card (OrderEightyOneClassThreeModel k) ≤ 81 := by
  have h := Nat.card_le_card_of_surjective _ (presented_word_surjective k)
  simpa only [Nat.card_prod, Nat.card_fin] using h

/-- A normalized chart of order eighty-one gives an exact five-relator presentation. -/
theorem orderEightyOne_classThree_presentation {G : Type*} [Group G] {b c q : Fin 3}
    {x y z w : G} (hG : Nat.card G = 81) (h : orderEightyOneChartRel 0 b c 1 q x y z w)
    (hgen : Subgroup.closure (Set.range (![x, y] : Fin 2 → G)) = ⊤) :
    ∃ π : FreeGroup (Fin 2) →* G, Function.Surjective π ∧
      π.ker = Subgroup.normalClosure (Set.range (orderEightyOneClassThreeRelators (b, c, q))) := by
  let g : Fin 2 → G := ![x, y]
  let f := FreeGroup.lift g
  let r := Set.range (orderEightyOneClassThreeRelators (b, c, q))
  have hf : Function.Surjective f := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hgen
  have hx : f X = x := FreeGroup.lift_apply_of
  have hy : f Y = y := FreeGroup.lift_apply_of
  have hz : f Z = z := by
    change f ((X * Y)⁻¹ * (Y * X)) = z
    rw [map_mul, map_inv, map_mul, map_mul, hx, hy, h.yx, inv_mul_cancel_left]
  have hw : f W = w := by
    change f ((X * Z)⁻¹ * (Z * X)) = w
    have hzx : z * x = x * z * w := by simpa using h.zx
    rw [map_mul f _ (Z * X), map_inv f (X * Z), map_mul f X Z, map_mul f Z X,
      hx, hz, hzx, inv_mul_cancel_left]
  have hr : ∀ R ∈ r, f R = 1 := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change f (X ^ 3 * (W ^ (b : ℕ))⁻¹) = 1
      simp only [map_mul, map_inv, map_pow, hx, hw, h.xCube, Fin.val_zero, pow_zero,
        one_mul, mul_inv_cancel]
    · change f (Y ^ 3 * (W ^ (c : ℕ))⁻¹) = 1
      simp only [map_mul, map_inv, map_pow, hy, hw, h.yCube, mul_inv_cancel]
    · change f ((Z * Y) * (Y * Z * W ^ (q : ℕ))⁻¹) = 1
      simp only [map_mul, map_inv, map_pow, hz, hy, hw, h.zy, mul_inv_cancel]
    · change f ((W * X) * (X * W)⁻¹) = 1
      simp only [map_mul, map_inv, hw, hx, (h.central x).eq, mul_inv_cancel]
    · change f ((W * Y) * (Y * W)⁻¹) = 1
      simp only [map_mul, map_inv, hw, hy, (h.central y).eq, mul_inv_cancel]
  let φ : OrderEightyOneClassThreeModel (b, c, q) →* G := PresentedGroup.toGroup hr
  have hcomp : φ.comp (PresentedGroup.mk r) = f := rfl
  have hsurj : Function.Surjective φ := by
    intro t
    obtain ⟨u, hu⟩ := hf t
    exact ⟨PresentedGroup.mk r u, hu⟩
  have hcard : Nat.card (OrderEightyOneClassThreeModel (b, c, q)) ≤ Nat.card G := by
    rw [hG]
    exact orderEightyOneClassThreeModel_card_le (b, c, q)
  refine ⟨f, hf, ?_⟩
  rw [← hcomp, MonoidHom.ker_comp_of_injective _ _
    (hsurj.bijective_of_nat_card_le hcard).injective]
  exact QuotientGroup.ker_mk' _

end Erdos1160

/-- info: 'Erdos1160.orderEightyOneClassThreeModel_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.orderEightyOneClassThreeModel_card_le

/-- info: 'Erdos1160.orderEightyOne_classThree_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.orderEightyOne_classThree_presentation
