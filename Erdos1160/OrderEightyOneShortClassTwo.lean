module

public import Erdos1160.CentralPresentationCount
public import Erdos1160.OrderEightyOneAbelianLifts
public import Mathlib.GroupTheory.PresentedGroup
import Erdos1160.AbelianProductUniversal
import Erdos1160.ClassThreeRawMove
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Short presentations for nonabelian central charts of order eighty-one

The central generator is a commutator, so it can be removed from the generating
set. Its cube relation follows from the cube relation of a quotient generator.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private def swapDiscrepancy {G : Type*} [Group G] (x y : G) : G := (x * y)⁻¹ * (y * x)

private theorem swapDiscrepancy_eq {G : Type*} [Group G] (x y : G) :
    y * x = x * y * swapDiscrepancy x y := by unfold swapDiscrepancy; group

private theorem cube_swapDiscrepancy {G : Type*} [Group G] (x y : G)
    (hz : ∀ t, Commute (swapDiscrepancy x y) t)
    (hy : Commute (y ^ 3) x) : swapDiscrepancy x y ^ 3 = 1 := by
  have h := centralSwapPowers hz (by simpa using swapDiscrepancy_eq x y) 1 3
    (p := 1)
  have h' : x * y ^ 3 = x * y ^ 3 * swapDiscrepancy x y ^ 3 := by
    simpa only [pow_one, Nat.one_mul, hy.eq] using h
  exact mul_left_cancel (by simpa only [mul_one] using h'.symm)

private theorem central_of_lift {G : Type*} [Group G] {d : ℕ} (X : Fin d → G) (z : G)
    (hX : Function.Surjective (FreeGroup.lift X)) (hc : ∀ i, Commute z (X i)) :
    ∀ e, Commute z e := by
  have ht : centralizer ({z} : Set G) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.lift_surjective_iff_closure_range_eq_top.mp hX, closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hc i).symm.eq
  intro e
  exact (Subgroup.mem_centralizer_singleton_iff.mp (ht ▸ mem_top e)).symm

private theorem card_le_of_central_powers {G : Type} [Group G] {d : ℕ}
    (m : Fin d → ℕ) (X : Fin d → G) (z : G)
    (hX : Function.Surjective (FreeGroup.lift X)) (hz : ∀ t, Commute z t) (hz3 : z ^ 3 = 1)
    (hpow : ∀ i, X i ^ m i ∈ zpowers z)
    (hcomm : ∀ i j, X j * X i * (X i * X j)⁻¹ ∈ zpowers z)
    [Finite (AbelianProduct m)] : Finite G ∧ Nat.card G ≤ 3 * Nat.card (AbelianProduct m) := by
  let L := zpowers z
  let : L.Normal := normal_of_le_center (zpowers_le.mpr (mem_center_iff.mpr fun g => (hz g).symm.eq))
  let q := QuotientGroup.mk' L
  have hqgen : Function.Surjective (FreeGroup.lift (q ∘ X)) := by
    have he : FreeGroup.lift (q ∘ X) = q.comp (FreeGroup.lift X) := by
      apply FreeGroup.ext_hom
      intro i
      simp
    rw [he]
    exact (QuotientGroup.mk'_surjective L).comp hX
  have hqpow (i : Fin d) : q (X i) ^ m i = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hpow i)
  have hqcomm (i j : Fin d) : Commute (q (X i)) (q (X j)) := by
    have h := (QuotientGroup.eq_one_iff (N := L) _).mpr (hcomm i j)
    change q (X j * X i * (X i * X j)⁻¹) = 1 at h
    rw [map_mul, map_inv, map_mul, map_mul] at h
    exact (eq_of_mul_inv_eq_one h).symm
  obtain ⟨e, he, _⟩ := exists_surjective_abelianProduct_hom m (q ∘ X)
    (FreeGroup.lift_surjective_iff_closure_range_eq_top.mp hqgen) hqpow hqcomm
  let : Finite (G ⧸ L) := Finite.of_surjective e he
  have hdiv : orderOf z ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hz3
  have hLpos : Nat.card L ≠ 0 := by
    rw [Nat.card_zpowers]
    intro h
    rw [h] at hdiv
    norm_num at hdiv
  let : Finite L := Nat.finite_of_card_ne_zero hLpos
  let : Finite G := Finite.of_equiv ((G ⧸ L) × L) (Subgroup.groupEquivQuotientProdSubgroup (s := L)).symm
  refine ⟨‹Finite G›, ?_⟩
  rw [← L.card_mul_index, L.index_eq_card]
  exact Nat.mul_le_mul ((Nat.card_zpowers z).le.trans (Nat.le_of_dvd (by decide) hdiv))
    (Nat.card_le_card_of_surjective e he)

/-- The four relators for the mixed quotient chart. -/
@[no_expose] def order81MixedClassTwoRelator (a b : Fin 3) (i : Fin 4) : FreeGroup (Fin 2) :=
  let x := FreeGroup.of 0
  let y := FreeGroup.of 1
  let z := swapDiscrepancy x y
  ![x ^ 9 * (z ^ (a : ℕ))⁻¹, y ^ 3 * (z ^ (b : ℕ))⁻¹,
    z * x * (x * z)⁻¹, z * y * (y * z)⁻¹] i

/-- The seven relators for the rank-three quotient chart with central third lift. -/
@[no_expose] def order81RankThreeClassTwoRelator (a b c : Fin 3) (i : Fin 7) : FreeGroup (Fin 3) :=
  let x := FreeGroup.of 0
  let y := FreeGroup.of 1
  let w := FreeGroup.of 2
  let z := swapDiscrepancy x y
  ![x ^ 3 * (z ^ (a : ℕ))⁻¹, y ^ 3 * (z ^ (b : ℕ))⁻¹, w ^ 3 * (z ^ (c : ℕ))⁻¹,
    z * x * (x * z)⁻¹, z * y * (y * z)⁻¹, w * x * (x * w)⁻¹, w * y * (y * w)⁻¹] i

private theorem lift_mk_surjective {d : ℕ} (R : Set (FreeGroup (Fin d))) :
    Function.Surjective (FreeGroup.lift (PresentedGroup.of : Fin d → PresentedGroup R)) := by
  have he : FreeGroup.lift (PresentedGroup.of : Fin d → PresentedGroup R) = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  rw [he]
  exact PresentedGroup.mk_surjective R

private theorem card_mixed_class_two (a b : Fin 3) :
    Finite (PresentedGroup (Set.range (order81MixedClassTwoRelator a b))) ∧
      Nat.card (PresentedGroup (Set.range (order81MixedClassTwoRelator a b))) ≤ 81 := by
  let R := Set.range (order81MixedClassTwoRelator a b)
  let G := PresentedGroup R
  let X : Fin 2 → G := PresentedGroup.of
  let x := X 0
  let y := X 1
  let z := swapDiscrepancy x y
  have h (i : Fin 4) : PresentedGroup.mk R (order81MixedClassTwoRelator a b i) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self i)
  have hx : x ^ 9 = z ^ (a : ℕ) := eq_of_mul_inv_eq_one (by
    simpa [order81MixedClassTwoRelator, swapDiscrepancy, x, y, z, X, G, PresentedGroup.of] using h 0)
  have hy : y ^ 3 = z ^ (b : ℕ) := eq_of_mul_inv_eq_one (by
    simpa [order81MixedClassTwoRelator, swapDiscrepancy, x, y, z, X, G, PresentedGroup.of] using h 1)
  have hzx : Commute z x := eq_of_mul_inv_eq_one (by
    simpa [order81MixedClassTwoRelator, swapDiscrepancy, x, y, z, X, G, PresentedGroup.of] using h 2)
  have hzy : Commute z y := eq_of_mul_inv_eq_one (by
    simpa [order81MixedClassTwoRelator, swapDiscrepancy, x, y, z, X, G, PresentedGroup.of] using h 3)
  have hz := central_of_lift X z (lift_mk_surjective R) (by
    intro i; fin_cases i; exact hzx; exact hzy)
  have hz3 : z ^ 3 = 1 := cube_swapDiscrepancy x y hz (hy ▸ (hz x).pow_left (b : ℕ))
  have hyx : y * x = z * (x * y) := (swapDiscrepancy_eq x y).trans (hz (x * y)).symm.eq
  have hdiff : y * x * (x * y)⁻¹ = z := by rw [hyx, mul_assoc, mul_inv_cancel, mul_one]
  have hdiff' : x * y * (y * x)⁻¹ = z⁻¹ := by rw [← hdiff]; group
  let m : Fin 2 → ℕ := ![9, 3]
  let : ∀ i, NeZero (m i) := by intro i; fin_cases i; exact ⟨by decide⟩; exact ⟨by decide⟩
  have hm : Nat.card (AbelianProduct m) = 27 := by
    simp [AbelianProduct, Fin.prod_univ_two, m, ZMod.card]
  rw [show (81 : ℕ) = 3 * Nat.card (AbelianProduct m) by rw [hm]]
  apply card_le_of_central_powers m X z (lift_mk_surjective R) hz hz3
  · intro i
    fin_cases i
    · change x ^ 9 ∈ zpowers z
      rw [hx]; exact pow_mem (mem_zpowers z) _
    · change y ^ 3 ∈ zpowers z
      rw [hy]; exact pow_mem (mem_zpowers z) _
  · intro i j
    fin_cases i <;> fin_cases j
    · simp
    · change y * x * (x * y)⁻¹ ∈ zpowers z
      rw [hdiff]; exact mem_zpowers z
    · change x * y * (y * x)⁻¹ ∈ zpowers z
      rw [hdiff']; exact inv_mem (mem_zpowers z)
    · simp

private theorem card_rank_three_class_two (a b c : Fin 3) :
    Finite (PresentedGroup (Set.range (order81RankThreeClassTwoRelator a b c))) ∧
      Nat.card (PresentedGroup (Set.range (order81RankThreeClassTwoRelator a b c))) ≤ 81 := by
  let R := Set.range (order81RankThreeClassTwoRelator a b c)
  let G := PresentedGroup R
  let X : Fin 3 → G := PresentedGroup.of
  let x := X 0
  let y := X 1
  let w := X 2
  let z := swapDiscrepancy x y
  have h (i : Fin 7) : PresentedGroup.mk R (order81RankThreeClassTwoRelator a b c i) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self i)
  have hx : x ^ 3 = z ^ (a : ℕ) := eq_of_mul_inv_eq_one (by
    simpa [order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, z, X, G, PresentedGroup.of] using h 0)
  have hy : y ^ 3 = z ^ (b : ℕ) := eq_of_mul_inv_eq_one (by
    simpa [order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, z, X, G, PresentedGroup.of] using h 1)
  have hw : w ^ 3 = z ^ (c : ℕ) := eq_of_mul_inv_eq_one (by
    simpa [order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, w, z, X, G, PresentedGroup.of] using h 2)
  have hzx : Commute z x := eq_of_mul_inv_eq_one (by
    simpa [order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, z, X, G, PresentedGroup.of] using h 3)
  have hzy : Commute z y := eq_of_mul_inv_eq_one (by
    simpa [order81RankThreeClassTwoRelator, swapDiscrepancy, x, y, z, X, G, PresentedGroup.of] using h 4)
  have hwx : Commute w x := eq_of_mul_inv_eq_one (by
    simpa [order81RankThreeClassTwoRelator, w, x, X, PresentedGroup.of] using h 5)
  have hwy : Commute w y := eq_of_mul_inv_eq_one (by
    simpa [order81RankThreeClassTwoRelator, w, y, X, PresentedGroup.of] using h 6)
  have hzw : Commute z w := ((hwx.mul_right hwy).inv_right.mul_right (hwy.mul_right hwx)).symm
  have hz := central_of_lift X z (lift_mk_surjective R) (by
    intro i; fin_cases i; exact hzx; exact hzy; exact hzw)
  have hz3 : z ^ 3 = 1 := cube_swapDiscrepancy x y hz (by rw [hy]; exact (hz x).pow_left _)
  have hyx : y * x = z * (x * y) := (swapDiscrepancy_eq x y).trans (hz (x * y)).symm.eq
  have hdiff : y * x * (x * y)⁻¹ = z := by rw [hyx, mul_assoc, mul_inv_cancel, mul_one]
  have hdiff' : x * y * (y * x)⁻¹ = z⁻¹ := by rw [← hdiff]; group
  let m : Fin 3 → ℕ := fun _ => 3
  have hm : Nat.card (AbelianProduct m) = 27 := by
    simp [AbelianProduct, m, ZMod.card]
  rw [show (81 : ℕ) = 3 * Nat.card (AbelianProduct m) by rw [hm]]
  apply card_le_of_central_powers m X z (lift_mk_surjective R) hz hz3
  · intro i
    fin_cases i
    · change x ^ 3 ∈ zpowers z
      rw [hx]; exact pow_mem (mem_zpowers z) _
    · change y ^ 3 ∈ zpowers z
      rw [hy]; exact pow_mem (mem_zpowers z) _
    · change w ^ 3 ∈ zpowers z
      rw [hw]; exact pow_mem (mem_zpowers z) _
  · intro i j
    fin_cases i <;> fin_cases j
    · simp
    · change y * x * (x * y)⁻¹ ∈ zpowers z
      rw [hdiff]; exact mem_zpowers z
    · change w * x * (x * w)⁻¹ ∈ zpowers z
      rw [hwx.eq, mul_inv_cancel]; exact one_mem _
    · change x * y * (y * x)⁻¹ ∈ zpowers z
      rw [hdiff']; exact inv_mem (mem_zpowers z)
    · simp
    · change w * y * (y * w)⁻¹ ∈ zpowers z
      rw [hwy.eq, mul_inv_cancel]; exact one_mem _
    · change x * w * (w * x)⁻¹ ∈ zpowers z
      rw [hwx.eq, mul_inv_cancel]; exact one_mem _
    · change y * w * (w * y)⁻¹ ∈ zpowers z
      rw [hwy.eq, mul_inv_cancel]; exact one_mem _
    · simp

private theorem presented_mulEquiv {d : ℕ} {J G : Type} [Group G] [Finite G]
    (r : J → FreeGroup (Fin d)) (X : Fin d → G) (hG : Nat.card G = 81)
    (hF : Finite (PresentedGroup (Set.range r)) ∧ Nat.card (PresentedGroup (Set.range r)) ≤ 81)
    (hX : Function.Surjective (FreeGroup.lift X)) (hr : ∀ i, FreeGroup.lift X (r i) = 1) :
    Nonempty (G ≃* PresentedGroup (Set.range r)) := by
  let : Finite (PresentedGroup (Set.range r)) := hF.1
  have h (w : FreeGroup (Fin d)) (hw : w ∈ Set.range r) : FreeGroup.lift X w = 1 := by
    obtain ⟨i, rfl⟩ := hw
    exact hr i
  let f := PresentedGroup.toGroup h
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨w, hw⟩ := hX g
    exact ⟨PresentedGroup.mk _ w, hw⟩
  have hbij := hf.bijective_of_nat_card_le (hF.2.trans_eq hG.symm)
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

/-- A noncommuting mixed chart is isomorphic to its four-relator presentation. -/
theorem order81_mixed_class_two_presented {G : Type} [Group G] [Finite G] {a b : Fin 3}
    (hG : Nat.card G = 81) (h : Order81CentralChart G 9 3 1 a b 0 1 0 0) :
    Nonempty (G ≃* PresentedGroup (Set.range (order81MixedClassTwoRelator a b))) := by
  obtain ⟨x, y, w, v, hv, _, hx, hy, hw, hyx, _, _, hbij⟩ := h
  have hw1 : w = 1 := by simpa using hw
  have hz : swapDiscrepancy x y = v := by
    change (x * y)⁻¹ * (y * x) = v
    rw [hyx, show ((1 : Fin 3) : ℕ) = 1 from rfl, pow_one, mul_assoc v,
      (hv (x * y)).eq, inv_mul_cancel_left]
  let X : Fin 2 → G := ![x, y]
  let f := FreeGroup.lift X
  have hxr : x ∈ f.range := ⟨FreeGroup.of 0, FreeGroup.lift_apply_of⟩
  have hyr : y ∈ f.range := ⟨FreeGroup.of 1, FreeGroup.lift_apply_of⟩
  have hvr : v ∈ f.range := by
    rw [← hz]
    exact f.range.mul_mem (f.range.inv_mem (f.range.mul_mem hxr hyr)) (f.range.mul_mem hyr hxr)
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨⟨i, j, k, l⟩, rfl⟩ := hbij.2 g
    change x ^ (i : ℕ) * y ^ (j : ℕ) * w ^ (k : ℕ) * v ^ (l : ℕ) ∈ f.range
    rw [hw1, one_pow, mul_one]
    exact f.range.mul_mem (f.range.mul_mem (f.range.pow_mem hxr _) (f.range.pow_mem hyr _))
      (f.range.pow_mem hvr _)
  refine presented_mulEquiv _ X hG (card_mixed_class_two a b) hf ?_
  intro i
  have he0 : f (FreeGroup.of 0) = x := FreeGroup.lift_apply_of
  have he1 : f (FreeGroup.of 1) = y := FreeGroup.lift_apply_of
  have hmapz : f (swapDiscrepancy (FreeGroup.of 0) (FreeGroup.of 1)) = v := by
    simpa only [swapDiscrepancy, map_mul, map_inv, he0, he1] using hz
  change f (order81MixedClassTwoRelator a b i) = 1
  fin_cases i <;> simp [order81MixedClassTwoRelator, he0, he1, hmapz,
    hx, hy, (hv x).eq, (hv y).eq]

/-- A rank-three chart with central third lift is isomorphic to its seven-relator presentation. -/
theorem order81_rank_three_class_two_presented {G : Type} [Group G] [Finite G] {a b c : Fin 3}
    (hG : Nat.card G = 81) (h : Order81CentralChart G 3 3 3 a b c 1 0 0) :
    Nonempty (G ≃* PresentedGroup (Set.range (order81RankThreeClassTwoRelator a b c))) := by
  obtain ⟨x, y, w, v, hv, _, hx, hy, hw, hyx, hwx, hwy, hbij⟩ := h
  have hz : swapDiscrepancy x y = v := by
    change (x * y)⁻¹ * (y * x) = v
    rw [hyx, show ((1 : Fin 3) : ℕ) = 1 from rfl, pow_one, mul_assoc v,
      (hv (x * y)).eq, inv_mul_cancel_left]
  let X : Fin 3 → G := ![x, y, w]
  let f := FreeGroup.lift X
  have hxr : x ∈ f.range := ⟨FreeGroup.of 0, FreeGroup.lift_apply_of⟩
  have hyr : y ∈ f.range := ⟨FreeGroup.of 1, FreeGroup.lift_apply_of⟩
  have hwr : w ∈ f.range := ⟨FreeGroup.of 2, FreeGroup.lift_apply_of⟩
  have hvr : v ∈ f.range := by
    rw [← hz]
    exact f.range.mul_mem (f.range.inv_mem (f.range.mul_mem hxr hyr)) (f.range.mul_mem hyr hxr)
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨⟨i, j, k, l⟩, rfl⟩ := hbij.2 g
    change x ^ (i : ℕ) * y ^ (j : ℕ) * w ^ (k : ℕ) * v ^ (l : ℕ) ∈ f.range
    exact f.range.mul_mem (f.range.mul_mem (f.range.mul_mem
      (f.range.pow_mem hxr _) (f.range.pow_mem hyr _)) (f.range.pow_mem hwr _)) (f.range.pow_mem hvr _)
  refine presented_mulEquiv _ X hG (card_rank_three_class_two a b c) hf ?_
  intro i
  have he0 : f (FreeGroup.of 0) = x := FreeGroup.lift_apply_of
  have he1 : f (FreeGroup.of 1) = y := FreeGroup.lift_apply_of
  have he2 : f (FreeGroup.of 2) = w := FreeGroup.lift_apply_of
  have hmapz : f (swapDiscrepancy (FreeGroup.of 0) (FreeGroup.of 1)) = v := by
    simpa only [swapDiscrepancy, map_mul, map_inv, he0, he1] using hz
  have hwx' : w * x = x * w := by simpa using hwx
  have hwy' : w * y = y * w := by simpa using hwy
  change f (order81RankThreeClassTwoRelator a b c i) = 1
  fin_cases i <;> simp [order81RankThreeClassTwoRelator, he0, he1, he2, hmapz,
    hx, hy, hw, (hv x).eq, (hv y).eq, hwx', hwy']

end Erdos1160
