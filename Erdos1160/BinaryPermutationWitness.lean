module

public import Erdos1160.BinaryPermutationChart
public import Erdos1160.HigmanDisjointFamily

/-!
# Triangular group witnesses outside the direct-product image

A group with a direct factor of order two has a central involution that
cannot be a product of squares. A checked square word for each central
involution excludes every group in the direct-product image.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

namespace BinaryPermutationChart

variable {n : ℕ}

/-- The product of squares of the entries, in their given order. -/
def squareProduct (c : BinaryPermutationChart n) (h : c.InversesChecked) :
    List (Point n) → Point n
  | [] => origin n
  | x :: xs => c.mulPoint h (c.mulPoint h x x) (c.squareProduct h xs)

abbrev SquareProductsChecked (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (witness : Point n → List (Point n)) :=
  ∀ x : Point n, c.mulPoint h x x = origin n →
    (∀ j : Fin n, c.mulPoint h x ((c.gen h j) (origin n)) =
      c.mulPoint h ((c.gen h j) (origin n)) x) →
    c.squareProduct h (witness x) = x

theorem one_eq_origin (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h) :
    letI := c.group h hsq hc ho
    (1 : Point n) = origin n := rfl

private theorem two_mul_self (x : C2) : x * x = 1 := by
  rcases Cancellation.eq_one_or_eq_c x with rfl | rfl
  · exact one_mul _
  · exact Cancellation.c_mul_c

private theorem map_squareProduct (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h)
    (xs : List (Point n)) :
    letI := c.group h hsq hc ho
    ∀ f : Point n →* C2, f (c.squareProduct h xs) = 1 := by
  let _ := c.group h hsq hc ho
  intro f
  induction xs with
  | nil => exact f.map_one
  | cons x xs ih =>
    rw [squareProduct, ← c.mul_eq_mulPoint h hsq hc ho, ← c.mul_eq_mulPoint h hsq hc ho,
      map_mul, map_mul, two_mul_self, ih, mul_one]

/-- The square certificates exclude a direct factor of order two. -/
theorem no_double_of_square_products (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h)
    (witness : Point n → List (Point n)) (hw : c.SquareProductsChecked h witness)
    {G : Type} [Group G] :
    letI := c.group h hsq hc ho
    ¬ Nonempty (G × C2 ≃* Point n) := by
  let _ := c.group h hsq hc ho
  rintro ⟨e⟩
  let a : G × C2 := (1, Cancellation.c)
  let x := e a
  have hxs : c.mulPoint h x x = origin n := by
    rw [← c.mul_eq_mulPoint h hsq hc ho, ← c.one_eq_origin h hsq hc ho]
    change e a * e a = 1
    rw [← map_mul, ← e.map_one]
    congr 1
    exact Prod.ext (one_mul _) (Cancellation.c_mul_c)
  have hxc (y : Point n) : Commute x y := by
    obtain ⟨z, rfl⟩ := e.surjective y
    have haz : Commute a z := by
      exact Prod.ext ((Commute.one_left z.1).eq) (mul_comm _ _)
    exact haz.map e
  have hxw := hw x hxs (fun j => by
    rw [← c.mul_eq_mulPoint h hsq hc ho, ← c.mul_eq_mulPoint h hsq hc ho]
    exact (hxc _).eq)
  let f : Point n →* C2 := (MonoidHom.snd G C2).comp e.symm.toMonoidHom
  have hf : f x = 1 := hxw ▸ c.map_squareProduct h hsq hc ho (witness x) f
  have hfx : f x = Cancellation.c := by simp [f, x, a]
  exact Cancellation.c_ne_one (hfx.symm.trans hf)

/-- The finite group carried by a certified triangular permutation chart. -/
def finiteGroup (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h) :
    FiniteGrp.{0} :=
  letI := c.group h hsq hc ho
  FiniteGrp.of (Point n)

theorem card_finiteGroup (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h) :
    Nat.card (c.finiteGroup h hsq hc ho) = 2 ^ n := by
  change Nat.card (Fin (2 ^ n)) = 2 ^ n
  rw [Nat.card_fin]

end BinaryPermutationChart

/-- Any disjoint list of witnesses outside the doubled image contributes
its length to the difference between consecutive dyadic counts. -/
theorem witnesses_le_dyadic_gap {n m : ℕ} (hn : 0 < n) (G : Fin m → FiniteGrp.{0})
    (hG : ∀ i, Nat.card (G i) = 2 ^ n)
    (hdistinct : ∀ i j, Nonempty (G i ≃* G j) → i = j)
    (hundoubled : ∀ (i : Fin m) (H : FiniteGrp.{0}), ¬ Nonempty (H × C2 ≃* G i)) :
    m ≤ g (2 ^ n) - g (2 ^ (n - 1)) := by
  let F (i : Fin m) := cls (G i)
  have hF : Function.Injective F := fun i j h => hdistinct i j ((cls_eq_iff _ _).mp h)
  have hsub : Set.range F ⊆ Higman.outsideDoubleClasses n := by
    rintro x ⟨i, rfl⟩
    refine ⟨⟨G i, hG i, rfl⟩, ?_⟩
    rintro ⟨_, ⟨H, _, rfl⟩, heq⟩
    rw [doubleClass_cls, cls_eq_iff] at heq
    exact hundoubled i H heq
  have h := Set.ncard_le_ncard hsub (Higman.outsideDoubleClasses_finite n)
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hF, Nat.card_fin,
    Higman.ncard_outsideDoubleClasses n hn] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.witnesses_le_dyadic_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.witnesses_le_dyadic_gap
