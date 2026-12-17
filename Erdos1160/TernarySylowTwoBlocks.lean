module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

set_option autoImplicit false

open scoped Matrix MatrixGroups
open Matrix

namespace Erdos1160

local instance ternarySylowTwoBlocksPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance ternarySylowTwoBlocksPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

private abbrev T := ZMod 3
private abbrev M := Matrix (Fin 2) (Fin 2) T
private abbrev L := GL (Fin 2) T

private abbrev L3 := GL (Fin 3) T

private def diagBlock : M × T →* Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) T where
  toFun p := fromBlocks p.1 0 0 (scalar (Fin 1) p.2)
  map_one' := by simp [fromBlocks_one]
  map_mul' p q := by
    change fromBlocks (p.1 * q.1) 0 0 (scalar (Fin 1) (p.2 * q.2)) =
        fromBlocks p.1 0 0 (scalar (Fin 1) p.2) * fromBlocks q.1 0 0 (scalar (Fin 1) q.2)
    rw [fromBlocks_multiply]
    simp [map_mul]

private theorem diagBlock_injective : Function.Injective diagBlock := by
  intro p q h
  apply Prod.ext
  · have h' := congrArg toBlocks₁₁ h
    simpa [diagBlock] using h'
  · have h' := congrArg (fun X => toBlocks₂₂ X 0 0) h
    simpa [diagBlock, scalar_apply] using h'

private def l3Reindex : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) T ≃* Matrix (Fin 3) (Fin 3) T :=
  (reindexAlgEquiv T T (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)).toMulEquiv

private def ternaryThreeHom (H : Subgroup L) : H × Tˣ →* L3 :=
  (Units.map (l3Reindex.toMonoidHom.comp diagBlock)).comp
    ((MulEquiv.prodUnits (M := M) (N := T)).symm.toMonoidHom.comp
      (H.subtype.prodMap (MonoidHom.id Tˣ)))

private theorem ternaryThreeHom_injective (H : Subgroup L) : Function.Injective (ternaryThreeHom H) := by
  have hinj : Function.Injective (H.subtype.prodMap (MonoidHom.id Tˣ)) := by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg (fun z : L × Tˣ => z.1) h))
      (congrArg (fun z : L × Tˣ => z.2) h)
  exact (Units.map_injective (l3Reindex.injective.comp diagBlock_injective)).comp
    (MulEquiv.prodUnits.symm.injective.comp hinj)

private abbrev ternaryThreeSubgroup (H : Subgroup L) := (ternaryThreeHom H).range

private noncomputable def threeEquiv (H : Subgroup L) : H × Tˣ ≃* ternaryThreeSubgroup H :=
  MonoidHom.ofInjective (ternaryThreeHom_injective H)

private theorem card_ternaryUnits : Nat.card Tˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

private theorem card_ternaryThreeSubgroup (H : Subgroup L) (hc : Nat.card H = 16) :
    Nat.card (ternaryThreeSubgroup H) = 32 := by
  rw [← Nat.card_congr (threeEquiv H).toEquiv, Nat.card_prod, hc, card_ternaryUnits]

private theorem units_ternary_sq (u : Tˣ) : u ^ 2 = 1 := ZMod.units_pow_card_sub_one_eq_one 3 u

private theorem card_ternaryThreeSquares (H : Subgroup L) (hs : Nat.card {p : H // p ^ 2 = 1} = 6) :
    Nat.card {p : ternaryThreeSubgroup H // p ^ 2 = 1} = 12 := by
  let e : {p : H × Tˣ // p ^ 2 = 1} ≃ {p : ternaryThreeSubgroup H // p ^ 2 = 1} :=
    (threeEquiv H).toEquiv.subtypeEquiv (fun p => by
      change p ^ 2 = 1 ↔ (threeEquiv H p) ^ 2 = 1
      rw [← map_pow, ← map_one (threeEquiv H)]
      exact (threeEquiv H).injective.eq_iff.symm)
  let e' : {p : H × Tˣ // p ^ 2 = 1} ≃
      {p : H // p ^ 2 = 1} × Tˣ :=
    { toFun := fun ⟨p, hp⟩ => (⟨p.1, by
        have ht := congrArg (MonoidHom.fst H Tˣ) hp
        rw [map_pow, map_one] at ht
        exact ht⟩, p.2)
      invFun := fun ⟨p, u⟩ => ⟨(p.1, u), Prod.ext (by simpa using p.2) (by simpa using units_ternary_sq u)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_congr e', Nat.card_prod, hs, card_ternaryUnits]

/-- A Sylow two subgroup of the ternary general linear group in dimension three
has order thirty-two and exactly twelve elements whose square is the identity. -/
theorem exists_sylow_two_ternary_three_of_two
    (h₂ : ∃ P : Sylow 2 (GL (Fin 2) (ZMod 3)),
      Nat.card P = 16 ∧ Nat.card {p : P // p ^ 2 = 1} = 6) : ∃ P : Sylow 2 (GL (Fin 3) (ZMod 3)),
    Nat.card P = 32 ∧ Nat.card {p : P // p ^ 2 = 1} = 12 := by
  obtain ⟨H, hc, hs⟩ := h₂
  let S := ternaryThreeSubgroup (H : Subgroup L)
  have hS : Nat.card S = 32 := card_ternaryThreeSubgroup _ hc
  have hp : IsPGroup 2 S := IsPGroup.of_card (n := 5) hS
  have hL : Nat.card (GL (Fin 3) (ZMod 3)) = 11232 := by
    exact (Matrix.card_GL_field (𝔽 := ZMod 3) 3).trans (by decide +kernel)
  have hindex : S.index = 351 := by
    have h := S.card_mul_index
    rw [hS, hL] at h
    omega
  exact ⟨hp.toSylow (by rw [hindex]; decide), hS, card_ternaryThreeSquares _ hs⟩

end Erdos1160

/-- info: 'Erdos1160.exists_sylow_two_ternary_three_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_two_ternary_three_of_two
