module

import all Erdos1160.OrderEightSemidihedralActionValidation
import all Erdos1160.OrderEightSemidihedralActionBlock0
import all Erdos1160.OrderEightSemidihedralActionBlock1
import all Erdos1160.OrderEightSemidihedralActionBlock2
import all Erdos1160.OrderEightSemidihedralActionBlock3
import all Erdos1160.OrderEightSemidihedralActionBlock4
import all Erdos1160.OrderEightSemidihedralActionBlock5
import all Erdos1160.OrderEightSemidihedralActionBlock6
import all Erdos1160.OrderEightSemidihedralActionBlock7
import all Erdos1160.OrderEightSemidihedralActionBlock8
import all Erdos1160.OrderEightSemidihedralActionBlock9
import all Erdos1160.OrderEightSemidihedralActionBlock10
import all Erdos1160.TernarySylowTwoOrderEightHoms
import all Erdos1160.TernarySylowTwoMatrices
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases

/-!
# Source changes of generators for semidihedral action models
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem row_sound (k : Fin 264) : RowValid k ∧ RowRelabeled k := by
  have h (b : Fin 11) (r : Fin 24) : RowValid (rowBlock b r) ∧ RowRelabeled (rowBlock b r) := by
    fin_cases b
    · exact sd16_block_0 r
    · exact sd16_block_1 r
    · exact sd16_block_2 r
    · exact sd16_block_3 r
    · exact sd16_block_4 r
    · exact sd16_block_5 r
    · exact sd16_block_6 r
    · exact sd16_block_7 r
    · exact sd16_block_8 r
    · exact sd16_block_9 r
    · exact sd16_block_10 r
  let b : Fin 11 := ⟨k.val / 24, by omega⟩
  let r : Fin 24 := ⟨k.val % 24, by omega⟩
  have hk : rowBlock b r = k := by
    apply Fin.ext
    change k.val / 24 * 24 + k.val % 24 = k.val
    omega
  exact hk ▸ h b r

private theorem row_valid (k : Fin 264) : RowValid k := (row_sound k).1

private theorem row_relabeled (k : Fin 264) : RowRelabeled k := (row_sound k).2

private def encodeRow (k : Fin 264) : Σ i : Fin 5, {t : Fin 3 → Code // admissible i t} :=
  ⟨(raw k).1, ⟨rowTuple k, (row_valid k).1⟩⟩

private theorem encodeRow_surjective : Function.Surjective encodeRow := by
  have hcard : Nat.card (Σ i : Fin 5, {t : Fin 3 → Code // admissible i t}) = 264 := by
    rw [Nat.card_sigma]
    simp only [card_admissible]
    decide
  have hinj : Function.Injective encodeRow := by
    intro x y h
    exact row_key_injective (congrArg (fun z => (z.1, z.2.val)) h)
  exact ((Nat.bijective_iff_injective_and_card _).2 ⟨hinj, (Nat.card_fin 264).trans hcard.symm⟩).surjective

set_option maxRecDepth 16000 in
private theorem normalize_semidihedral_action (i : Fin 5) (φ : OrderEightParent i →* ternaryTwoSubgroup) :
    ∃ r : Fin 65, (orderEightSemidihedralActions r).1 = i ∧
      ∃ u : OrderEightParent i ≃* OrderEightParent i,
        ∀ x : OrderEightParent i, φ (u x) =
          codeEquiv (decodeLabel ((orderEightSemidihedralActions r).2 x)) := by
  let tuple (j : Fin 3) := codeEquiv.symm (φ (orderEightGen i j))
  have hword (x : OrderEightParent i) : codeEquiv (codeWord i tuple x) = φ x := by
    conv_rhs => rw [orderEight_gen_factorization i x]
    simp only [codeWord, decode_mul, decode_pow, tuple, Equiv.apply_symm_apply, map_mul, map_pow]
  have hvalid : admissible i tuple := by
    refine ⟨fun j => codeEquiv.injective ?_, fun x y => codeEquiv.injective ?_⟩
    · rw [decode_pow, decode_one]
      change (codeEquiv (codeEquiv.symm (φ (orderEightGen i j)))) ^ _ = 1
      rw [Equiv.apply_symm_apply, ← map_pow, orderEight_gen_order_pow, map_one]
    · let x' : OrderEightParent i := x
      let y' : OrderEightParent i := y
      rw [decode_mul]
      exact (hword (x' * y')).trans ((φ.map_mul x' y').trans
        (congrArg₂ (· * ·) (hword x').symm (hword y').symm))
  obtain ⟨k, hk⟩ := encodeRow_surjective ⟨i, ⟨tuple, hvalid⟩⟩
  have hp := congrArg (fun z => (z.1, z.2.val) :
    (Σ i : Fin 5, {t : Fin 3 → Code // admissible i t}) → Fin 5 × (Fin 3 → Code)) hk
  have hidx : (raw k).1 = i := congrArg Prod.fst hp
  have htuple : rowTuple k = tuple := congrArg Prod.snd hp
  obtain ⟨hr, hm, hi, ht⟩ := row_relabeled k
  let u₀ : OrderEightParent i → OrderEightParent i := rowRelabel k
  have hu₀ : Function.Bijective u₀ := ⟨hi, Finite.surjective_of_injective hi⟩
  let u : OrderEightParent i ≃* OrderEightParent i :=
    { Equiv.ofBijective u₀ hu₀ with
      map_mul' := fun x y => by
        change rowRelabel k (parentMul i x y) = parentMul i (rowRelabel k x) (rowRelabel k y)
        rw [← hidx]
        exact hm x y }
  refine ⟨(raw k).2.2.1, hr.trans hidx, u, fun x => ?_⟩
  let x' : Fin 8 := x
  change φ (u x) = codeEquiv (decodeLabel ((rowRepresentative k).2 x'))
  rw [← hword (u x), ← htuple, ht x']
  have hw := (row_valid k).2 (rowRelabel k x)
  have he : codeWord i (rowTuple k) (u x) = decodeLabel ((raw k).2.1 (rowRelabel k x)) := by
    change codeWord i (rowTuple k) (rowRelabel k x) = _
    rw [← hidx]
    exact hw
  exact congrArg codeEquiv he

/-- A 65-model cover works for actions with image in any subgroup of the
semidihedral Sylow two subgroup. The certificate uses only source automorphisms. -/
private theorem exists_semidihedral_order_eight_action_models {P S : Type} [Group P] [Finite P]
    [Group S] [Finite S] (g : S →* MulAut P) (f : S →* ternaryTwoSubgroup)
    (hf : Function.Injective f) :
    ∃ (I : Type) (_ : Finite I) (model : I → FiniteGrp.{0}), Nat.card I ≤ 65 ∧
      ∀ (i : Fin 5) (φ : OrderEightParent i →* S),
        ∃ j, Nonempty ((P ⋊[g.comp φ] OrderEightParent i) ≃* model j) := by
  classical
  let R (r : Fin 65) := orderEightSemidihedralActions r
  let realizes (r : Fin 65) (χ : OrderEightParent (R r).1 →* S) :=
    ∀ x, f (χ x) = codeEquiv (decodeLabel ((R r).2 x))
  let I := {r : Fin 65 // ∃ χ, realizes r χ}
  let χ (r : I) := r.property.choose
  let (i : Fin 5) (ψ : OrderEightParent i →* S) : Finite (P ⋊[g.comp ψ] OrderEightParent i) :=
    Finite.of_equiv (P × OrderEightParent i) SemidirectProduct.equivProd.symm
  let model (r : I) := FiniteGrp.of (P ⋊[g.comp (χ r)] OrderEightParent (R r.val).1)
  refine ⟨I, inferInstance, model, (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
    (Nat.card_fin 65), ?_⟩
  intro i φ
  obtain ⟨r, hi, u, hu⟩ := normalize_semidihedral_action i (f.comp φ)
  change (R r).1 = i at hi
  subst i
  let ψ := φ.comp u.toMonoidHom
  have hψ : realizes r ψ := hu
  let j : I := ⟨r, ψ, hψ⟩
  have hχ : ∀ x : OrderEightParent (R r).1, χ j x = ψ x :=
    fun x => hf ((j.property.choose_spec x).trans (hψ x).symm)
  refine ⟨j, ⟨SemidirectProduct.congr (MulEquiv.refl P) u.symm ?_⟩⟩
  intro x
  have he : χ j (u.symm x) = φ x := by rw [hχ]; exact congrArg φ (u.apply_symm_apply x)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he]
  rfl

end Erdos1160
