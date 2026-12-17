module

public import Erdos1160.FrattiniKernelSquareSubgroupAction
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Conjugation on a Frattini kernel of type C4 × C4

The action fixes the subgroup of squares. In the two cyclic coordinates
it is therefore represented by the identity plus twice a binary matrix.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

/-- The product of two cyclic groups of order four. -/
abbrev FourTimesFourKernel := Multiplicative (ZMod 4 × ZMod 4)

local instance fourTimesFourFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance fourTimesFourDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private def fourTimesFourFirstBit (i : Fin 16) (j : ℕ) : ZMod 4 :=
  if i.val.testBit j then 2 else 0

private def fourTimesFourActionAdd (i : Fin 16) (x : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (x.1 + fourTimesFourFirstBit i 0 * x.1 + fourTimesFourFirstBit i 1 * x.2,
   x.2 + fourTimesFourFirstBit i 2 * x.1 + fourTimesFourFirstBit i 3 * x.2)

private def fourTimesFourActionMap (i : Fin 16) (x : FourTimesFourKernel) : FourTimesFourKernel :=
  Multiplicative.ofAdd (fourTimesFourActionAdd i x.toAdd)

private theorem fourTimesFourActionMap_sq :
    ∀ (i : Fin 16) (x : FourTimesFourKernel),
      fourTimesFourActionMap i (fourTimesFourActionMap i x) = x := by
  decide +kernel

private def fourTimesFourAut (i : Fin 16) : MulAut FourTimesFourKernel where
  toFun := fourTimesFourActionMap i
  invFun := fourTimesFourActionMap i
  left_inv := fourTimesFourActionMap_sq i
  right_inv := fourTimesFourActionMap_sq i
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change fourTimesFourActionAdd i (x.toAdd + y.toAdd) =
      fourTimesFourActionAdd i x.toAdd + fourTimesFourActionAdd i y.toAdd
    apply Prod.ext <;> dsimp [fourTimesFourActionAdd] <;> ring

private theorem fourTimesFourAut_zero : fourTimesFourAut 0 = 1 := by
  apply MulEquiv.ext
  intro x
  exact (by decide +kernel : ∀ z : FourTimesFourKernel, fourTimesFourActionMap 0 z = z) x

private theorem fourTimesFourAut_fixes_squares (i : Fin 16) (x : FourTimesFourKernel) :
    fourTimesFourAut i (x ^ 2) = x ^ 2 :=
  (by decide +kernel : ∀ (j : Fin 16) (a : FourTimesFourKernel),
    fourTimesFourActionMap j (a ^ 2) = a ^ 2) i x

private theorem fourTimesFourAut_is_exhaustive (α : MulAut FourTimesFourKernel)
    (hα : ∀ x, α (x ^ 2) = x ^ 2) : ∃ i, fourTimesFourAut i = α := by
  let x : FourTimesFourKernel := Multiplicative.ofAdd (1, 0)
  let y : FourTimesFourKernel := Multiplicative.ofAdd (0, 1)
  have hx : α x ^ 2 = x ^ 2 := (map_pow α x 2).symm.trans (hα x)
  have hy : α y ^ 2 = y ^ 2 := (map_pow α y 2).symm.trans (hα y)
  have ht : ∀ a b : FourTimesFourKernel, a ^ 2 = x ^ 2 → b ^ 2 = y ^ 2 →
      ∃ i : Fin 16, fourTimesFourActionMap i x = a ∧ fourTimesFourActionMap i y = b := by
    decide +kernel
  obtain ⟨i, hi₁, hi₂⟩ := ht _ _ hx hy
  have hrep : ∀ a : FourTimesFourKernel, x ^ a.toAdd.1.val * y ^ a.toAdd.2.val = a := by
    decide +kernel
  refine ⟨i, MulEquiv.ext fun a => ?_⟩
  change (fourTimesFourAut i) x = α x at hi₁
  change (fourTimesFourAut i) y = α y at hi₂
  rw [← hrep a, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hi₁, hi₂]

private theorem fourTimesFourAut_injective : Function.Injective fourTimesFourAut := by
  intro i j hij
  let x : FourTimesFourKernel := Multiplicative.ofAdd (1, 0)
  let y : FourTimesFourKernel := Multiplicative.ofAdd (0, 1)
  have hi : ∀ a b : Fin 16, fourTimesFourActionMap a x = fourTimesFourActionMap b x →
      fourTimesFourActionMap a y = fourTimesFourActionMap b y → a = b := by
    decide +kernel
  exact hi i j (congrArg (fun f : MulAut FourTimesFourKernel => f x) hij)
    (congrArg (fun f : MulAut FourTimesFourKernel => f y) hij)

private theorem fourTimesFour_card_square_range :
    Nat.card (powMonoidHom 2 : FourTimesFourKernel →* FourTimesFourKernel).range = 4 := by
  let : DecidablePred (fun x : FourTimesFourKernel =>
      x ∈ (powMonoidHom 2 : FourTimesFourKernel →* FourTimesFourKernel).range) :=
    fun x => inferInstanceAs (Decidable (∃ y : FourTimesFourKernel, y ^ 2 = x))
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem fourTimesFour_frattini_actions {P Q : Type*}
    [Group P] [Finite P] [CommGroup Q]
    (hP : Nat.card P = 512) (S : GroupExtension FourTimesFourKernel P Q)
    (hΦ : S.inl.range = frattini P) (hQ : ∀ q : Q, q ^ 2 = 1) (x : P) :
    ∃ i : Fin 16, fourTimesFourAut i = S.conjAct x := by
  have hfour : ∀ a : FourTimesFourKernel, a ^ 4 = 1 := by decide +kernel
  exact fourTimesFourAut_is_exhaustive _ (frattini_extension_fixes_kernel_squares
    hP S hΦ hQ hfour fourTimesFour_card_square_range x)

end Erdos1160

/-- info: '_private.Erdos1160.FourTimesFourFrattiniAction.0.Erdos1160.fourTimesFour_frattini_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fourTimesFour_frattini_actions
