module

public import Erdos1160.RankFiveElementaryPivot

/-!
# Rank-five charts with a common line of action

The first r lifts act by independent transvections with one common image line.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

/-- The elementary abelian kernel of order thirty-two. -/
abbrev RankFiveThirtyTwoLineKernel := Multiplicative (Fin 5 → ZMod 2)

/-- The binary quotient of a rank-five group. -/
abbrev RankFiveThirtyTwoLineQuotient := Multiplicative (Fin 5 → ZMod 2)

local instance rankFiveThirtyTwoLineKernelFintype : Fintype RankFiveThirtyTwoLineKernel :=
  inferInstanceAs (Fintype (Fin 5 → ZMod 2))

/-- Add coordinate `j.succ` to coordinate zero. -/
def rankFiveThirtyTwoLineTransvection (j : Fin 4) : MulAut RankFiveThirtyTwoLineKernel :=
  let f (z : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 := z + Pi.single 0 (z j.succ)
  have hzero (z : Fin 5 → ZMod 2) : f z 0 = z 0 + z j.succ := by
    change z 0 + (Pi.single (0 : Fin 5) (z j.succ) : Fin 5 → ZMod 2) 0 = _
    rw [Pi.single_eq_same]
  have hrest (z : Fin 5 → ZMod 2) (i : Fin 5) (hi : i ≠ 0) : f z i = z i := by
    change z i + (Pi.single (0 : Fin 5) (z j.succ) : Fin 5 → ZMod 2) i = _
    rw [Pi.single_eq_of_ne hi, add_zero]
  have hinv : Function.Involutive f := by
    intro z
    funext i
    by_cases hi : i = 0
    · subst i
      rw [hzero, hzero, hrest _ _ (Fin.succ_ne_zero _), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [hrest _ _ hi, hrest _ _ hi]
  (show (Fin 5 → ZMod 2) ≃+ (Fin 5 → ZMod 2) from
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' a b := by
        funext i
        by_cases hi : i = 0
        · subst i
          simp only [hzero, Pi.add_apply]
          ac_rfl
        · simp only [hrest _ _ hi, Pi.add_apply] }).toMultiplicative

/-- The kernel coordinate read by an active lift. -/
def rankFiveThirtyTwoLineCoordinate (r : Fin 5) (i : Fin 5) (hi : i.val < r.val) : Fin 5 :=
  ⟨i.val + 1, by omega⟩

/-- The first `r` lifts act by the canonical transvections. -/
def rankFiveThirtyTwoLineAction (r : Fin 5) (i : Fin 5) : MulAut RankFiveThirtyTwoLineKernel :=
  if hi : i.val < r.val then rankFiveThirtyTwoLineTransvection ⟨i.val, by omega⟩ else 1

/-- The additive formula for an active lift on the kernel. -/
theorem rankFiveThirtyTwoLineAction_toAdd (r : Fin 5) (i : Fin 5) (hi : i.val < r.val)
    (z : RankFiveThirtyTwoLineKernel) :
    (rankFiveThirtyTwoLineAction r i z).toAdd =
      z.toAdd + Pi.single 0 (z.toAdd (rankFiveThirtyTwoLineCoordinate r i hi)) := by
  rw [rankFiveThirtyTwoLineAction, dite_eq_left hi]
  rfl

/-- A passive lift acts trivially. -/
theorem rankFiveThirtyTwoLineAction_passive (r : Fin 5) (i : Fin 5) (hi : ¬ i.val < r.val) :
    rankFiveThirtyTwoLineAction r i = 1 := by
  rw [rankFiveThirtyTwoLineAction, dite_eq_right hi]

/-- A marked rank-five extension with the canonical line action. -/
def RankFiveThirtyTwoLineActionChart (r : Fin 5) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension RankFiveThirtyTwoLineKernel P RankFiveThirtyTwoLineQuotient) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ i, S.conjAct (x i) = rankFiveThirtyTwoLineAction r i


/-- The linear form of a multiplicative binary kernel automorphism. -/
def rankFiveThirtyTwoLinearAction (a : MulAut RankFiveThirtyTwoLineKernel) :
    (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
  (AddEquiv.toMultiplicative.symm a).toAddMonoidHom.toZModLinearMap 2

/-- The difference from the identity in binary coordinates. -/
def rankFiveThirtyTwoDeviation (a : MulAut RankFiveThirtyTwoLineKernel) :
    (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
  rankFiveThirtyTwoLinearAction a - LinearMap.id

end Erdos1160
