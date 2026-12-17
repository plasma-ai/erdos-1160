module

public import Erdos1160.HigmanNoncentralThirdLayerEightFullActionCount

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The strict upper relators using neither of the two outer generators. -/
abbrev FullActionEightStrictPair (d : ℕ) :=
  {p : Idx d // p.val.1 < p.val.2 ∧ 2 ≤ p.val.1.val}

/-- The two generators outside the kernel of the action on the third layer. -/
def fullActionEightOutside {d : ℕ} (hd : 2 ≤ d) (a : Fin 2) : Fin d :=
  Fin.castLE hd a

/-- Each outside index precedes every index in the centralizer. -/
theorem fullActionEightOutside_lt {d : ℕ} (hd : 2 ≤ d) (a : Fin 2) {i : Fin d}
    (hi : 2 ≤ i.val) : fullActionEightOutside hd a < i := a.isLt.trans_le hi

/-- Collect the natural exponent of a bottom coordinate in a mixed word. -/
def eightMixedExponent {d k : ℕ} (c : NoncentralEightRelatorData d k)
    (i : Fin d) (p : Idx d) (b : Fin 3) : ℕ :=
  ∑ j : Fin k, ((c.coeff p).1 j).val * (c.action i j b).val

/-- Jacobi reconstructs an upper bottom bit using the retained upper lower
coordinates, mixed action and bottom square bits. -/
def noncentralEightStrictBit {d k : ℕ} (c : NoncentralEightRelatorData d k)
    (p : FullActionEightStrictPair d) (a : Fin 2) : ZMod 2 :=
  let i := p.val.val.1
  let j := p.val.val.2
  let hd : 2 ≤ d := p.property.2.trans p.val.val.1.isLt.le
  let x := fullActionEightOutside hd a
  let q : Idx d := ⟨(x, i), (fullActionEightOutside_lt hd a p.property.2).le⟩
  let s : Idx d := ⟨(x, j), ((fullActionEightOutside_lt hd a p.property.2).trans p.property.1).le⟩
  ((eightMixedExponent c x p.val 0 + eightMixedExponent c j q 0 + eightMixedExponent c i s 0 +
    (c.baseSquare 0).val * (eightMixedExponent c x p.val 1 / 2) +
    (c.baseSquare 1).val * (eightMixedExponent c x p.val 2 / 2) : ℕ) : ZMod 2)

/-- The abelian lower form has no symplectic pairs. The two outer
Jacobi equations recover both omitted bottom bits on strict inner pairs. -/
def FullActionAbelianNoncentralEightRelators {d k : ℕ} (s : ℕ)
    (c : NoncentralEightRelatorData d k) : Prop :=
  FullActionNonabelianNoncentralEightRelators 0 s c ∧
  ∀ (p : FullActionEightStrictPair d) (a : Fin 2),
    (c.coeff p.val).2 a.succ = noncentralEightStrictBit c p a

/-- Groups with the abelian chart and the indicated interior mixed rank. -/
def HasFullActionAbelianNoncentralEightChart (d k s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : NoncentralEightRelatorData d k,
    FullActionAbelianNoncentralEightRelators s c ∧ Nonempty (NoncentralEightChart c G)

end Erdos1160.Higman
