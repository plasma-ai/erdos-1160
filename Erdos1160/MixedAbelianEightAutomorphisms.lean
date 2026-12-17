module

public import Erdos1160.OrderEightAutomorphismCount
public import Mathlib.Data.Fin.VecNotation

/-!
# Automorphisms of the mixed abelian group of order eight

The automorphisms in additive coordinates send `(x, y)` to
`(a * x + 2 * b * y, c * x + y)`, with `a` odd and `b` and `c` binary.
-/

@[expose] public section

namespace Erdos1160

/-- The direct product of cyclic groups of orders four and two. -/
abbrev MixedAbelianKernelEight := Multiplicative (ZMod 4 × ZMod 2)

local instance : Fintype MixedAbelianKernelEight := inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance : DecidableEq MixedAbelianKernelEight := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

def mixedAbelianMap (i : Fin 8) (z : MixedAbelianKernelEight) : MixedAbelianKernelEight :=
  let x := z.toAdd.1
  let y := z.toAdd.2
  let a : ZMod 4 := if i.val < 4 then 1 else 3
  let b : ZMod 4 := ((i.val / 2 % 2 : ℕ) : ZMod 4)
  let c : ZMod 2 := i.val
  Multiplicative.ofAdd (a * x + 2 * b * (y.val : ZMod 4),
    c * ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x + y)

def mixedAbelianInverseIndex (i : Fin 8) : Fin 8 :=
  if i = 3 then 7 else if i = 7 then 3 else i

theorem mixedAbelianMap_mul : ∀ (i : Fin 8) (x y : MixedAbelianKernelEight),
    mixedAbelianMap i (x * y) = mixedAbelianMap i x * mixedAbelianMap i y := by
  decide +kernel

theorem mixedAbelianMap_left_inverse :
    ∀ (i : Fin 8) (x : MixedAbelianKernelEight),
      mixedAbelianMap (mixedAbelianInverseIndex i) (mixedAbelianMap i x) = x := by
  decide +kernel

theorem mixedAbelianMap_right_inverse :
    ∀ (i : Fin 8) (x : MixedAbelianKernelEight),
      mixedAbelianMap i (mixedAbelianMap (mixedAbelianInverseIndex i) x) = x := by
  decide +kernel

/-- The eight automorphisms of the mixed abelian kernel. -/
def mixedAbelianEightAut (i : Fin 8) : MulAut MixedAbelianKernelEight where
  toFun := mixedAbelianMap i
  invFun := mixedAbelianMap (mixedAbelianInverseIndex i)
  left_inv := mixedAbelianMap_left_inverse i
  right_inv := mixedAbelianMap_right_inverse i
  map_mul' := mixedAbelianMap_mul i

/-- The explicit mixed-kernel automorphism table covers every automorphism. -/
theorem mixedAbelianEightAut_surjective : Function.Surjective mixedAbelianEightAut := by
  let : Finite (MulAut MixedAbelianKernelEight) := Finite.of_injective
    (fun α : MulAut MixedAbelianKernelEight => (α : MixedAbelianKernelEight → MixedAbelianKernelEight))
    DFunLike.coe_injective
  have hi : Function.Injective mixedAbelianEightAut := by
    intro i j h
    let x : MixedAbelianKernelEight := Multiplicative.ofAdd (1, 0)
    let y : MixedAbelianKernelEight := Multiplicative.ofAdd (0, 1)
    have htable : Function.Injective (fun i => (mixedAbelianMap i x, mixedAbelianMap i y)) := by
      intro a b hab
      have hdec : ∀ i j : Fin 8,
          (mixedAbelianMap i (Multiplicative.ofAdd (1, 0)),
            mixedAbelianMap i (Multiplicative.ofAdd (0, 1))) =
          (mixedAbelianMap j (Multiplicative.ofAdd (1, 0)),
            mixedAbelianMap j (Multiplicative.ofAdd (0, 1))) → i = j := by
        decide +kernel
      exact hdec a b hab
    exact htable (congrArg (fun f : MulAut MixedAbelianKernelEight => (f x, f y)) h)
  exact ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi, (Nat.card_fin 8).trans card_mulAut_cyclic_four_times_two.symm⟩).2

/-- Representatives for the three nonidentity involution conjugacy classes. -/
def mixedAbelianEightInvolutionRep (i : Fin 3) : MulAut MixedAbelianKernelEight :=
  mixedAbelianEightAut (![1, 2, 4] i)

theorem mixedAbelianEightInvolutionRep_ne_one (i : Fin 3) :
    mixedAbelianEightInvolutionRep i ≠ 1 := by
  intro h
  have hi : ∀ j : Fin 3, ∃ z : MixedAbelianKernelEight, mixedAbelianMap (![1, 2, 4] j) z ≠ z := by
    decide +kernel
  obtain ⟨z, hz⟩ := hi i
  exact hz (congrArg (fun f : MulAut MixedAbelianKernelEight => f z) h)

theorem mixedAbelianEightInvolutionRep_sq (i : Fin 3) :
    mixedAbelianEightInvolutionRep i ^ 2 = 1 := by
  have hi : ∀ (j : Fin 3) (z : MixedAbelianKernelEight),
      mixedAbelianMap (![1, 2, 4] j) (mixedAbelianMap (![1, 2, 4] j) z) = z := by
    decide +kernel
  exact MulEquiv.ext (hi i)

/-- Every nonidentity involution is conjugate to a listed representative. -/
theorem mixedAbelianEight_involution_conj (α : MulAut MixedAbelianKernelEight)
    (hα : α ≠ 1) (hα₂ : α ^ 2 = 1) :
    ∃ (i : Fin 3) (e : MulAut MixedAbelianKernelEight),
      (MulAut.conj e) α = mixedAbelianEightInvolutionRep i := by
  have htable : ∀ i : Fin 8,
      (∃ z, mixedAbelianMap i z ≠ z) →
      (∀ z, mixedAbelianMap i (mixedAbelianMap i z) = z) →
      ∃ (j : Fin 3) (k : Fin 8), ∀ z,
        mixedAbelianMap k (mixedAbelianMap i (mixedAbelianMap (mixedAbelianInverseIndex k) z)) =
          mixedAbelianMap (![1, 2, 4] j) z := by
    decide +kernel
  obtain ⟨i, rfl⟩ := mixedAbelianEightAut_surjective α
  have hne : ∃ z, mixedAbelianMap i z ≠ z := by
    by_contra! h
    exact hα (MulEquiv.ext h)
  have hs (z : MixedAbelianKernelEight) : mixedAbelianMap i (mixedAbelianMap i z) = z := by
    exact congrArg (fun f : MulAut MixedAbelianKernelEight => f z) hα₂
  obtain ⟨j, k, hjk⟩ := htable i hne hs
  refine ⟨j, mixedAbelianEightAut k, MulEquiv.ext fun z => ?_⟩
  rw [MulAut.conj_apply]
  exact hjk z

/-- The fixed subgroup of each listed involution has four elements. -/
theorem mixedAbelianEightInvolutionRep_fixed_card (i : Fin 3) :
    Nat.card {a : MixedAbelianKernelEight // mixedAbelianEightInvolutionRep i a = a} = 4 := by
  change Nat.card {a : MixedAbelianKernelEight // mixedAbelianMap (![1, 2, 4] i) a = a} = 4
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ j : Fin 3,
    Fintype.card {a : MixedAbelianKernelEight // mixedAbelianMap (![1, 2, 4] j) a = a} = 4) i

/-- The norm kernel has four elements for either reflection class and
eight elements for the inversion class. -/
theorem mixedAbelianEightInvolutionRep_norm_card (i : Fin 3) :
    Nat.card {a : MixedAbelianKernelEight // a * mixedAbelianEightInvolutionRep i a = 1} =
      (![4, 4, 8] : Fin 3 → ℕ) i := by
  change Nat.card {a : MixedAbelianKernelEight // a * mixedAbelianMap (![1, 2, 4] i) a = 1} = _
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ j : Fin 3,
    Fintype.card {a : MixedAbelianKernelEight // a * mixedAbelianMap (![1, 2, 4] j) a = 1} =
      (![4, 4, 8] : Fin 3 → ℕ) j) i

end Erdos1160

/-- info: 'Erdos1160.mixedAbelianEight_involution_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedAbelianEight_involution_conj
