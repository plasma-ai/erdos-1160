module

public import Erdos1160.PrimeSquareAutOrder
public import Erdos1160.QuinaryColumns
public import Mathlib.Algebra.Group.MinimalAxioms
import Erdos1160.QuinaryDiagonalSearch

/-!
# A 32-element Sylow two-subgroup of the quinary plane automorphism group
-/

@[expose] public section

namespace Erdos1160

def quinaryMonomialFirstExponent (i : Fin 32) : ℕ := i.val % 4

def quinaryMonomialSecondExponent (i : Fin 32) : ℕ := (i.val / 4) % 4

def quinaryMonomialSwapBit (i : Fin 32) : ℕ := i.val / 16

private def monomialColumns (i : Fin 32) : QuinaryColumns :=
  let a : ZMod 5 := 2 ^ quinaryMonomialFirstExponent i
  let b : ZMod 5 := 2 ^ quinaryMonomialSecondExponent i
  if quinaryMonomialSwapBit i = 0 then ((a, 0), (0, b)) else ((0, b), (a, 0))

/-- Multiplication of quinary monomial matrices, using the two diagonal
exponents and the permutation bit. -/
def quinaryMonomialMul (i j : Fin 32) : Fin 32 :=
  let a := if quinaryMonomialSwapBit i = 0 then quinaryMonomialFirstExponent j else quinaryMonomialSecondExponent j
  let b := if quinaryMonomialSwapBit i = 0 then quinaryMonomialSecondExponent j else quinaryMonomialFirstExponent j
  Fin.ofNat 32 ((quinaryMonomialFirstExponent i + a) % 4 + 4 * ((quinaryMonomialSecondExponent i + b) % 4) +
    16 * ((quinaryMonomialSwapBit i + quinaryMonomialSwapBit j) % 2))

def quinaryMonomialInv (i : Fin 32) : Fin 32 :=
  let a := if quinaryMonomialSwapBit i = 0 then quinaryMonomialFirstExponent i else quinaryMonomialSecondExponent i
  let b := if quinaryMonomialSwapBit i = 0 then quinaryMonomialSecondExponent i else quinaryMonomialFirstExponent i
  Fin.ofNat 32 ((4 - a) % 4 + 4 * ((4 - b) % 4) + 16 * quinaryMonomialSwapBit i)

private theorem monomialColumns_det : ∀ i, quinaryColumnsDet (monomialColumns i) ≠ 0 := by
  decide +kernel

@[no_expose] noncomputable def quinaryMonomialAutomorphism (i : Fin 32) : MulAut (Multiplicative QuinaryPlane) :=
  quinaryColumnsMulAut (monomialColumns i) (monomialColumns_det i)

private theorem automorphism_apply (i : Fin 32) (v : QuinaryPlane) :
    (quinaryMonomialAutomorphism i (Multiplicative.ofAdd v)).toAdd = quinaryColumnsApply (monomialColumns i) v :=
  quinaryColumnsMulAut_apply _ _ _

private theorem columns_injective : Function.Injective monomialColumns := by
  unfold Function.Injective
  decide +kernel

theorem quinaryMonomialAutomorphism_injective : Function.Injective quinaryMonomialAutomorphism := by
  intro i j h
  apply columns_injective
  apply Prod.ext
  · simpa [automorphism_apply, quinaryColumnsApply] using
      congrArg (fun a : MulAut (Multiplicative QuinaryPlane) =>
        (a (Multiplicative.ofAdd (1, 0))).toAdd) h
  · simpa [automorphism_apply, quinaryColumnsApply] using
      congrArg (fun a : MulAut (Multiplicative QuinaryPlane) =>
        (a (Multiplicative.ofAdd (0, 1))).toAdd) h

private theorem columns_mul : ∀ i j : Fin 32,
    monomialColumns (quinaryMonomialMul i j) =
      (quinaryColumnsApply (monomialColumns i) (monomialColumns j).1,
        quinaryColumnsApply (monomialColumns i) (monomialColumns j).2) := by
  decide +kernel

private theorem columns_apply_comp (a b : QuinaryColumns) (v : QuinaryPlane) :
    quinaryColumnsApply
        (quinaryColumnsApply a b.1, quinaryColumnsApply a b.2) v =
      quinaryColumnsApply a (quinaryColumnsApply b v) := by
  apply Prod.ext <;> simp [quinaryColumnsApply, smul_eq_mul] <;> ring

theorem quinaryMonomialAutomorphism_mul (i j : Fin 32) :
    quinaryMonomialAutomorphism (quinaryMonomialMul i j) =
      quinaryMonomialAutomorphism i * quinaryMonomialAutomorphism j := by
  apply MulEquiv.ext
  intro v
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective v
  apply Multiplicative.toAdd.injective
  rw [automorphism_apply, columns_mul, columns_apply_comp, MulAut.mul_apply]
  have h := automorphism_apply i ((quinaryMonomialAutomorphism j (Multiplicative.ofAdd x)).toAdd)
  change (quinaryMonomialAutomorphism i (quinaryMonomialAutomorphism j (Multiplicative.ofAdd x))).toAdd = _ at h
  rw [h, automorphism_apply]

private theorem automorphism_one : quinaryMonomialAutomorphism 0 = 1 := by
  apply MulEquiv.ext
  intro v
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective v
  apply Multiplicative.toAdd.injective
  rw [automorphism_apply]
  change quinaryColumnsApply ((1, 0), (0, 1)) x = x
  apply Prod.ext <;> simp [quinaryColumnsApply]

/-- The monomial coordinate group. -/
def QuinaryMonomial : Type := Fin 32

instance : Group QuinaryMonomial := by
  change Group (Fin 32)
  let : Mul (Fin 32) := ⟨quinaryMonomialMul⟩
  let : One (Fin 32) := ⟨0⟩
  let : Inv (Fin 32) := ⟨quinaryMonomialInv⟩
  apply Group.ofLeftAxioms
  · intro a b c
    apply quinaryMonomialAutomorphism_injective
    change quinaryMonomialAutomorphism (quinaryMonomialMul (quinaryMonomialMul a b) c) =
      quinaryMonomialAutomorphism (quinaryMonomialMul a (quinaryMonomialMul b c))
    simp only [quinaryMonomialAutomorphism_mul, mul_assoc]
  · change ∀ a : Fin 32, quinaryMonomialMul 0 a = a
    decide +kernel
  · change ∀ a : Fin 32, quinaryMonomialMul (quinaryMonomialInv a) a = 0
    decide +kernel

instance : Finite QuinaryMonomial := inferInstanceAs (Finite (Fin 32))

instance : Fintype QuinaryMonomial := inferInstanceAs (Fintype (Fin 32))

instance : DecidableEq QuinaryMonomial := inferInstanceAs (DecidableEq (Fin 32))

/-- The monomial coordinate group acts faithfully on the quinary plane. -/
@[no_expose] noncomputable def quinaryMonomialAut : QuinaryMonomial →* MulAut (Multiplicative QuinaryPlane) where
  toFun := quinaryMonomialAutomorphism
  map_one' := automorphism_one
  map_mul' := quinaryMonomialAutomorphism_mul

theorem quinaryMonomialAut_injective : Function.Injective quinaryMonomialAut :=
  quinaryMonomialAutomorphism_injective

/-- The monomial actions give a full Sylow two-subgroup of the quinary plane
automorphism group. -/
theorem exists_sylow_two_equiv_quinaryMonomial :
    ∃ S : Sylow 2 (MulAut (Multiplicative QuinaryPlane)), Nonempty (S ≃* QuinaryMonomial) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := quinaryMonomialAut
  have hG : IsPGroup 2 QuinaryMonomial := IsPGroup.of_card (n := 5) (Nat.card_fin 32)
  have hP : IsPGroup 2 f.range := hG.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨S, hS⟩ := hP.exists_le_sylow
  have hcard : Nat.card f.range = 32 :=
    (Nat.card_congr (MonoidHom.ofInjective quinaryMonomialAut_injective).symm.toEquiv).trans (Nat.card_fin 32)
  have hK : Nat.card (Multiplicative QuinaryPlane) = 25 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hbound : Nat.card S ≤ 32 := card_sylow_two_mulAut_twenty_five_le hK S
  let e := Subgroup.inclusion hS
  have hle : Nat.card f.range ≤ Nat.card S :=
    Nat.card_le_card_of_injective e (Subgroup.inclusion_injective hS)
  have he : Function.Bijective e :=
    (Nat.bijective_iff_injective_and_card e).mpr
      ⟨Subgroup.inclusion_injective hS, le_antisymm hle (hcard ▸ hbound)⟩
  exact ⟨S, ⟨(MulEquiv.ofBijective e he).symm.trans
    (MonoidHom.ofInjective quinaryMonomialAut_injective).symm⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_sylow_two_equiv_quinaryMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_two_equiv_quinaryMonomial
