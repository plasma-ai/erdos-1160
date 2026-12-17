module

public import Erdos1160.Classes
public import Erdos1160.TwoThreeFourPresentation
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.Group

/-!
# Extensions of two-generator groups with a triangle presentation

A kernel, two automorphisms, and the values of two relators determine a
presentation that maps onto an extension whenever the three-cycle lift has
cube one. The quotient by the presented kernel has at most 24 elements.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory

/-- The action of the two lifts and the values of their nontrivial relators. -/
structure TwoThreeFourLiftData (N : Type*) [Group N] where
  action : Bool → MulAut N
  square : N
  fourth : N

/-- The relators for kernel multiplication, lift conjugation, and the triangle words. -/
inductive TwoThreeFourRelatorKind (N : Type*) where
  | mul (n m : N)
  | conj (b : Bool) (n : N)
  | square
  | cube
  | fourth

/-- The relator word for a given relation and lift data. -/
def twoThreeFourRelator {N : Type*} [Group N] (d : TwoThreeFourLiftData N) :
    TwoThreeFourRelatorKind N → FreeGroup (Bool ⊕ N) :=
  let x (b : Bool) := FreeGroup.of (Sum.inl b : Bool ⊕ N)
  let k (n : N) := FreeGroup.of (Sum.inr n : Bool ⊕ N)
  fun r => match r with
    | .mul n m => k n * k m * (k (n * m))⁻¹
    | .conj b n => x b * k n * (k (d.action b n) * x b)⁻¹
    | .square => x false ^ 2 * (k d.square)⁻¹
    | .cube => x true ^ 3
    | .fourth => (x false * x true) ^ 4 * (k d.fourth)⁻¹

/-- The presentation with the specified kernel multiplication, conjugation,
and lifted triangle relators. -/
abbrev TwoThreeFourLiftGroup {N : Type*} [Group N] (d : TwoThreeFourLiftData N) :=
  PresentedGroup (Set.range (twoThreeFourRelator d))

private def twoThreeFourLift {N : Type*} [Group N] (d : TwoThreeFourLiftData N) (b : Bool) :
    TwoThreeFourLiftGroup d := PresentedGroup.of (Sum.inl b)

private theorem relator_eq_one {N : Type*} [Group N] (d : TwoThreeFourLiftData N) (r : TwoThreeFourRelatorKind N) :
    PresentedGroup.mk (Set.range (twoThreeFourRelator d)) (twoThreeFourRelator d r) = 1 :=
  PresentedGroup.one_of_mem (Set.mem_range_self r)

private def twoThreeFourKernelHom {N : Type*} [Group N] (d : TwoThreeFourLiftData N) :
    N →* TwoThreeFourLiftGroup d := by
  let k (n : N) : TwoThreeFourLiftGroup d := PresentedGroup.of (Sum.inr n)
  have hm (n m : N) : k n * k m = k (n * m) := by
    apply eq_of_mul_inv_eq_one
    let f := PresentedGroup.mk (Set.range (twoThreeFourRelator d))
    change f (FreeGroup.of (Sum.inr n)) * f (FreeGroup.of (Sum.inr m)) *
      (f (FreeGroup.of (Sum.inr (n * m))))⁻¹ = 1
    rw [← map_inv, ← map_mul, ← map_mul]
    exact relator_eq_one d (.mul n m)
  exact ⟨⟨k, mul_left_cancel ((hm 1 1).trans (by rw [one_mul, mul_one]))⟩, fun x y => (hm x y).symm⟩

private theorem twoThreeFourLift_kernel_mul {N : Type*} [Group N] (d : TwoThreeFourLiftData N)
    (b : Bool) (n : N) :
    twoThreeFourLift d b * twoThreeFourKernelHom d n =
      twoThreeFourKernelHom d (d.action b n) * twoThreeFourLift d b := by
  apply eq_of_mul_inv_eq_one
  let f := PresentedGroup.mk (Set.range (twoThreeFourRelator d))
  change f (FreeGroup.of (Sum.inl b)) * f (FreeGroup.of (Sum.inr n)) *
    (f (FreeGroup.of (Sum.inr (d.action b n))) * f (FreeGroup.of (Sum.inl b)))⁻¹ = 1
  rw [← map_mul, ← map_mul, ← map_inv, ← map_mul]
  exact relator_eq_one d (.conj b n)

private theorem twoThreeFour_kernel_normal {N : Type*} [Group N] (d : TwoThreeFourLiftData N) :
    (twoThreeFourKernelHom d).range.Normal := by
  let G := TwoThreeFourLiftGroup d
  let j := twoThreeFourKernelHom d
  let K := j.range
  have hnormalizer (b : Bool) : twoThreeFourLift d b ∈ Subgroup.normalizer (K : Set G) := by
    have hcomp : (MulAut.conj (twoThreeFourLift d b)).toMonoidHom.comp j =
        j.comp (d.action b).toMonoidHom := by
      apply MonoidHom.ext
      intro n
      change MulAut.conj (twoThreeFourLift d b) (j n) = j (d.action b n)
      rw [MulAut.conj_apply, twoThreeFourLift_kernel_mul, mul_inv_cancel_right]
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change j.range.map _ = j.range
    rw [← MonoidHom.range_comp]
    change ((MulAut.conj (twoThreeFourLift d b)).toMonoidHom.comp j).range = j.range
    rw [hcomp, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (d.action b).surjective, Subgroup.map_top, MonoidHom.range_eq_map]
  apply Subgroup.normalizer_eq_top_iff.mp
  change Subgroup.normalizer (K : Set G) = ⊤
  have hG : Subgroup.closure (Set.range (PresentedGroup.of : Bool ⊕ N → G)) = ⊤ :=
    PresentedGroup.closure_range_of _
  rw [eq_top_iff, ← hG, Subgroup.closure_le]
  rintro _ ⟨b | n, rfl⟩
  · exact hnormalizer b
  · exact Subgroup.le_normalizer (show j n ∈ j.range from ⟨n, rfl⟩)

private theorem twoThreeFourLift_relations {N : Type*} [Group N] (d : TwoThreeFourLiftData N) :
    twoThreeFourLift d false ^ 2 = twoThreeFourKernelHom d d.square ∧
      twoThreeFourLift d true ^ 3 = 1 ∧
      (twoThreeFourLift d false * twoThreeFourLift d true) ^ 4 = twoThreeFourKernelHom d d.fourth := by
  let f := PresentedGroup.mk (Set.range (twoThreeFourRelator d))
  refine ⟨eq_of_mul_inv_eq_one ?_, ?_, eq_of_mul_inv_eq_one ?_⟩
  · change f (FreeGroup.of (Sum.inl false)) ^ 2 * (f (FreeGroup.of (Sum.inr d.square)))⁻¹ = 1
    rw [← map_pow, ← map_inv, ← map_mul]
    exact relator_eq_one d .square
  · change f (FreeGroup.of (Sum.inl true)) ^ 3 = 1
    rw [← map_pow]
    exact relator_eq_one d .cube
  · change (f (FreeGroup.of (Sum.inl false)) * f (FreeGroup.of (Sum.inl true))) ^ 4 *
      (f (FreeGroup.of (Sum.inr d.fourth)))⁻¹ = 1
    rw [← map_mul, ← map_pow, ← map_inv, ← map_mul]
    exact relator_eq_one d .fourth

/-- The kernel presentation and triangle quotient bound the order of the lift group. -/
theorem twoThreeFourLiftGroup_finite_card_le {N : Type*} [Group N] [Finite N] (d : TwoThreeFourLiftData N) :
    Finite (TwoThreeFourLiftGroup d) ∧ Nat.card (TwoThreeFourLiftGroup d) ≤ Nat.card N * 24 := by
  classical
  let G := TwoThreeFourLiftGroup d
  let x := twoThreeFourLift d false
  let y := twoThreeFourLift d true
  let j := twoThreeFourKernelHom d
  let K := j.range
  let : K.Normal := twoThreeFour_kernel_normal d
  let q := QuotientGroup.mk' K
  have hj (n : N) : q (j n) = 1 :=
    (QuotientGroup.eq_one_iff (N := K) (j n)).2 (show j n ∈ j.range from ⟨n, rfl⟩)
  let H := Subgroup.closure ({q x, q y} : Set (G ⧸ K))
  have hgen : H = ⊤ := by
    have hcomap : H.comap q = ⊤ := by
      have hG : Subgroup.closure (Set.range (PresentedGroup.of : Bool ⊕ N → G)) = ⊤ :=
        PresentedGroup.closure_range_of _
      rw [eq_top_iff, ← hG, Subgroup.closure_le]
      rintro _ ⟨b | n, rfl⟩
      · cases b
        · change q x ∈ H
          exact Subgroup.subset_closure (by simp)
        · change q y ∈ H
          exact Subgroup.subset_closure (by simp)
      · change q (j n) ∈ H
        rw [hj]
        exact H.one_mem
    rw [eq_top_iff]
    intro u _
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K u
    exact show v ∈ H.comap q from hcomap ▸ Subgroup.mem_top v
  obtain ⟨hx, hy, hxy⟩ := twoThreeFourLift_relations d
  change x ^ 2 = j d.square at hx
  change y ^ 3 = 1 at hy
  change (x * y) ^ 4 = j d.fourth at hxy
  have hqx : q x ^ 2 = 1 := by rw [← map_pow, hx, hj]
  have hqy : q y ^ 3 = 1 := by rw [← map_pow, hy, map_one]
  have hqxy : (q x * q y) ^ 4 = 1 := by rw [← map_mul, ← map_pow, hxy, hj]
  obtain ⟨hfin, hcard⟩ := finite_and_card_le_of_two_three_four (q x) (q y) hqx hqy hqxy hgen
  let : Finite (G ⧸ K) := hfin
  let : Finite K := Finite.of_surjective j.rangeRestrict j.rangeRestrict_surjective
  let : Finite G := Finite.of_equiv ((G ⧸ K) × K) (Subgroup.groupEquivQuotientProdSubgroup (s := K)).symm
  refine ⟨inferInstanceAs (Finite G), ?_⟩
  change Nat.card G ≤ Nat.card N * 24
  rw [← K.card_mul_index, K.index_eq_card]
  exact Nat.mul_le_mul (Nat.card_le_card_of_surjective j.rangeRestrict j.rangeRestrict_surjective) hcard

/-- If the lifts and the kernel satisfy the presented relations, evaluation
maps the lift group onto the extension. -/
theorem twoThreeFourLiftGroup_surjects {N E Q : Type*} [Group N] [Group E] [Group Q]
    (d : TwoThreeFourLiftData N) (j : N →* E) (q : E →* Q) (lift : Bool → E)
    (hk : j.range = q.ker)
    (hgen : Subgroup.closure ({q (lift false), q (lift true)} : Set Q) = ⊤)
    (hc : ∀ b n, lift b * j n = j (d.action b n) * lift b)
    (hsq : lift false ^ 2 = j d.square) (hcube : lift true ^ 3 = 1)
    (hfour : (lift false * lift true) ^ 4 = j d.fourth) :
    ∃ f : TwoThreeFourLiftGroup d →* E, Function.Surjective f := by
  let eval : Bool ⊕ N → E := Sum.elim lift j
  have hrels : ∀ r ∈ Set.range (twoThreeFourRelator d), FreeGroup.lift eval r = 1 := by
    rintro _ ⟨r, rfl⟩
    cases r <;> simp [twoThreeFourRelator, eval, hc, hsq, hcube, hfour]
  let f : TwoThreeFourLiftGroup d →* E := PresentedGroup.toGroup hrels
  have hLift (b : Bool) : lift b ∈ f.range :=
    ⟨PresentedGroup.of (Sum.inl b), PresentedGroup.toGroup.of hrels⟩
  have hK : q.ker ≤ f.range := by
    rw [← hk]
    rintro _ ⟨n, rfl⟩
    exact ⟨PresentedGroup.of (Sum.inr n), PresentedGroup.toGroup.of hrels⟩
  have hmap : f.range.map q = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    refine Set.insert_subset_iff.mpr ⟨Subgroup.mem_map_of_mem q (hLift false), ?_⟩
    exact Set.singleton_subset_iff.mpr (Subgroup.mem_map_of_mem q (hLift true))
  have hcomap := Subgroup.comap_map_eq_self hK
  rw [hmap, Subgroup.comap_top] at hcomap
  exact ⟨f, MonoidHom.range_eq_top.mp hcomap.symm⟩

/-- info: 'Erdos1160.twoThreeFourLiftGroup_finite_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoThreeFourLiftGroup_finite_card_le

end Erdos1160
