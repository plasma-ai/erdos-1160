module

public import Erdos1160.CentralTwoForwardCover
public import Erdos1160.CentralTwoGeneratorColumns

import Mathlib.Tactic.Abel

/-!
# Transfer a binary extension using right products

The defining column walk gives every product from the lifted generators
and the central binary generator. Matching those products against a known
group proves both the cocycle laws and the group isomorphism.
-/

@[expose] public section

namespace Erdos1160

open CentralTwoGeneratorWords

variable {Q R I : Type} [Group Q] [Group R]

private theorem columnWalk_mul_prefix (gen : I → Q) (put : Q → I → ZMod 2)
    (a b t : Q) (xs : List I) :
    columnWalk gen put a (b * t) xs = columnWalk gen put (a * b) t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons i xs ih =>
      simp only [columnWalk, mul_assoc, ih]

/-- Checked generator products identify a decoded binary extension with a known group. -/
theorem centralTwoCocycle_and_mulEquiv_of_right_products [Finite Q]
    (w : CentralTwoGeneratorWords Q I) (put : Q → I → ZMod 2) (f : (Q × ZMod 2) ≃ R)
    (hone : f (1, 0) = 1)
    (hl : ∀ b, w.columnEval put 1 b = 0)
    (hgen : ∀ (x : Q × ZMod 2) i,
      f (centralTwoProduct (w.columnEval put) x (w.generator i, 0)) =
        f x * f (w.generator i, 0))
    (hcentral : ∀ x : Q × ZMod 2,
      f (centralTwoProduct (w.columnEval put) x (1, 1)) = f x * f (1, 1)) :
    ∃ hc : IsCentralTwoCocycle (w.columnEval put),
      Nonempty (centralTwoModel (w.columnEval put) hc ≃* R) := by
  let c := w.columnEval put
  have hgen' (a : Q) (u : ZMod 2) (i : I) :
      f (a * w.generator i, u + put a i) = f (a, u) * f (w.generator i, 0) := by
    simpa only [centralTwoProduct, add_zero, w.columnEval_generator] using hgen (a, u) i
  have hwalk (xs : List I) (a : Q) (u : ZMod 2) :
      f (a * (xs.map w.generator).prod, u + columnWalk w.generator put a 1 xs) =
        f (a, u) * (xs.map fun i => f (w.generator i, 0)).prod := by
    induction xs generalizing a u with
    | nil => simp [columnWalk]
    | cons i xs ih =>
        simp only [List.map_cons, List.prod_cons, columnWalk, mul_one, one_mul]
        have hshift : columnWalk w.generator put a (w.generator i) xs =
            columnWalk w.generator put (a * w.generator i) 1 xs := by
          simpa only [mul_one] using columnWalk_mul_prefix w.generator put a (w.generator i) 1 xs
        rw [hshift, ← mul_assoc, ← add_assoc, ih, hgen', mul_assoc]
  have hbase (x : Q × ZMod 2) (b : Q) :
      f (centralTwoProduct c x (b, 0)) = f x * f (b, 0) := by
    have hb := hwalk (w.word b) 1 0
    rw [w.prod_word, one_mul, zero_add, hone, one_mul] at hb
    change f (b, c 1 b) = _ at hb
    rw [show c 1 b = 0 from hl b] at hb
    have hx := hwalk (w.word b) x.1 x.2
    rw [w.prod_word, ← hb] at hx
    change f (x.1 * b, x.2 + 0 + c x.1 b) = _
    rw [add_zero]
    exact hx
  have hadd (x : Q × ZMod 2) (b : Q) :
      centralTwoProduct c (centralTwoProduct c x (b, 0)) (1, 1) =
        centralTwoProduct c x (b, 1) := by
    apply Prod.ext
    · change x.1 * b * 1 = x.1 * b
      rw [mul_one]
    · change x.2 + 0 + c x.1 b + 1 + c (x.1 * b) 1 = x.2 + 1 + c x.1 b
      rw [show c (x.1 * b) 1 = 0 from w.columnEval_one put _]
      abel
  have hmul (x y : Q × ZMod 2) : f (centralTwoProduct c x y) = f x * f y := by
    obtain ⟨b, v⟩ := y
    have h : v = 0 ∨ v = 1 := (by decide +kernel : ∀ v : ZMod 2, v = 0 ∨ v = 1) v
    rcases h with rfl | rfl
    · exact hbase x b
    · have hb : f (b, 1) = f (b, 0) * f (1, 1) := by
        simpa only [centralTwoProduct, mul_one, zero_add, add_zero, w.columnEval_one]
          using hcentral (b, 0)
      rw [← hadd x b, hcentral, hbase, hb, mul_assoc]
  have hassoc (x y z : Q × ZMod 2) :
      centralTwoProduct c (centralTwoProduct c x y) z =
        centralTwoProduct c x (centralTwoProduct c y z) := by
    apply f.injective
    rw [hmul, hmul, hmul, hmul, mul_assoc]
  have hc : IsCentralTwoCocycle c := by
    refine ⟨?_, hl, w.columnEval_one put⟩
    intro a b t
    have hs := congrArg Prod.snd (hassoc (a, 0) (b, 0) (t, 0))
    simpa only [centralTwoProduct, zero_add, add_zero] using hs
  exact ⟨hc, ⟨{ toEquiv := f, map_mul' := hmul }⟩⟩

end Erdos1160

/-- info: 'Erdos1160.centralTwoCocycle_and_mulEquiv_of_right_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralTwoCocycle_and_mulEquiv_of_right_products
