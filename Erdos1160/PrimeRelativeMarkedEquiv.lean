module

public import Erdos1160.PrimeTriangularPresentation

import all Erdos1160.PrimeTriangularPresentation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Marked equivalences from relative triangular presentations
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.PrimePresentation

open Subgroup
open scoped BigOperators commutatorElement

variable {G H : Type*} [Group G] [Group H]

private theorem generatorPrefix_full {n : ℕ} (x : Fin n → G) :
    generatorPrefix x n = closure (Set.range x) := by
  rw [generatorPrefix, show {j : Fin n | j.val < n} = Set.univ from
    Set.eq_univ_of_forall Fin.isLt, Set.image_univ]

/-- The cardinality of a generating tuple with specified relative indices
is the product of those indices. -/
theorem card_eq_prod_of_generatorPrefix_relIndex [Finite G] {n : ℕ}
    (x : Fin n → G) (r : Fin n → ℕ) (hx : closure (Set.range x) = ⊤)
    (hr : ∀ j : Fin n, (generatorPrefix x j.val).relIndex
      (generatorPrefix x (j.val + 1)) = r j) :
    Nat.card G = ∏ j, r j := by
  have hc : ∀ (i : ℕ) (hi : i ≤ n),
      Nat.card (generatorPrefix x i) = ∏ j : Fin i, r (Fin.castLE hi j) := by
    intro i
    induction i with
    | zero => intro hi; simp [generatorPrefix]
    | succ i ih =>
      intro hi
      let j : Fin n := ⟨i, hi⟩
      have hle : generatorPrefix x i ≤ generatorPrefix x (i + 1) :=
        generatorPrefix_mono x (Nat.le_succ i)
      have hs := (generatorPrefix x i).relIndex_mul_card (generatorPrefix x (i + 1))
      rw [inf_eq_left.mpr hle] at hs
      change (generatorPrefix x j.val).relIndex (generatorPrefix x (j.val + 1)) *
        Nat.card (generatorPrefix x i) = Nat.card (generatorPrefix x (i + 1)) at hs
      rw [hr j] at hs
      calc
        _ = r j * Nat.card (generatorPrefix x i) := hs.symm
        _ = (∏ k : Fin i, r (Fin.castLE (Nat.le_of_succ_le hi) k)) * r j := by
          rw [ih (Nat.le_of_succ_le hi), mul_comm]
        _ = _ := by
          rw [Fin.prod_univ_castSucc]
          rfl
  simpa only [generatorPrefix_full, hx, Subgroup.card_top, Fin.castLE_refl] using hc n le_rfl

private theorem card_generatorPrefix_le_prod [Finite G] {n : ℕ}
    (x : Fin n → G) (r : Fin n → ℕ) (hr : ∀ j, 0 < r j)
    (hn : ∀ j : Fin n, x j ∈ normalizer (generatorPrefix x j.val : Set G))
    (hp : ∀ j : Fin n, x j ^ r j ∈ generatorPrefix x j.val) :
    ∀ (i : ℕ) (hi : i ≤ n), Nat.card (generatorPrefix x i) ≤ ∏ j : Fin i, r (Fin.castLE hi j) := by
  intro i
  induction i with
  | zero => intro hi; simp [generatorPrefix]
  | succ i ih =>
    intro hi
    let j : Fin n := ⟨i, hi⟩
    have hs : Nat.card (generatorPrefix x (i + 1)) ≤ r j * Nat.card (generatorPrefix x i) := by
      change Nat.card (generatorPrefix x (j.val + 1)) ≤ _
      rw [generatorPrefix_succ x j]
      exact card_closure_insert_pow_le (hr j) _ _ (hn j) (hp j)
    calc
      _ ≤ r j * Nat.card (generatorPrefix x i) := hs
      _ ≤ r j * (∏ k : Fin i, r (Fin.castLE (Nat.le_of_succ_le hi) k)) :=
        Nat.mul_le_mul_left _ (ih (Nat.le_of_succ_le hi))
      _ = _ := by
        rw [Fin.prod_univ_castSucc, mul_comm]
        rfl

/-- Evaluation of a recorded word keeps the order of the powered generators. -/
def evalPowerWord {I : Type*} (x : I → G) (w : List (I × ℕ)) : G :=
  (w.map fun a => x a.1 ^ a.2).prod

theorem map_evalPowerWord {I : Type*} (f : G →* H) (x : I → G) (w : List (I × ℕ)) :
    f (evalPowerWord x w) = evalPowerWord (f ∘ x) w := by
  simp only [evalPowerWord, map_list_prod, List.map_map]
  apply congrArg List.prod
  apply congrArg (fun u : I × ℕ → H => w.map u)
  funext a
  exact map_pow f _ _

private theorem evalPowerWord_mem_generatorPrefix {n : ℕ} (x : Fin n → G)
    (w : List (Fin n × ℕ)) (i : ℕ) (hw : ∀ a ∈ w, a.1.val < i) :
    evalPowerWord x w ∈ generatorPrefix x i := by
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact (generatorPrefix x i).pow_mem (mem_generatorPrefix x a.1 (hw a ha)) a.2

/-- The inverse-first group commutator used in the Sims words. -/
def inverseFirstCommutator (x y : G) : G :=
  ⁅x⁻¹, y⁻¹⁆

/-- In the inverse-first convention, conjugating by the second input's
inverse multiplies the first input on the right by the commutator. -/
theorem conj_inv_eq_mul_inverseFirstCommutator (x y : G) :
    MulAut.conj y⁻¹ x = x * inverseFirstCommutator x y := by
  change y⁻¹ * x * (y⁻¹)⁻¹ = _
  simp only [inv_inv, inverseFirstCommutator, commutatorElement_def, mul_assoc, mul_inv_cancel_left]

/-- The recorded power and commutator words in collection order. -/
structure RelativeTriangularWords (n : ℕ) where
  power : Fin n → List (Fin n × ℕ)
  commutator : Fin n → Fin n → List (Fin n × ℕ)
  power_support : ∀ j a, a ∈ power j → a.1.val < j.val
  commutator_support : ∀ i j, i < j → ∀ a ∈ commutator i j, a.1.val < j.val

/-- Each common word is evaluated on the marked generators of its group. -/
def RelativeTriangularWords.RealizedBy {n : ℕ} (c : RelativeTriangularWords n)
    (r : Fin n → ℕ) (x : Fin n → G) : Prop :=
  (∀ j, x j ^ r j = evalPowerWord x (c.power j)) ∧
    ∀ i j, i < j → inverseFirstCommutator (x i) (x j) = evalPowerWord x (c.commutator i j)

/-- Common relative power and commutator words determine a marked equivalence
when both group orders equal the product of the relative orders. -/
theorem exists_markedMulEquiv_of_relativeWords [Finite G] [Finite H] {n : ℕ}
    (c : RelativeTriangularWords n) (r : Fin n → ℕ) (hr : ∀ j, 0 < r j)
    (x : Fin n → G) (y : Fin n → H)
    (hx : closure (Set.range x) = ⊤) (hy : closure (Set.range y) = ⊤)
    (hG : Nat.card G = ∏ j, r j) (hH : Nat.card H = ∏ j, r j)
    (hcx : c.RealizedBy r x) (hcy : c.RealizedBy r y) :
    ∃ e : G ≃* H, ∀ j, e (x j) = y j := by
  let v (j : Fin n) := (x j, y j)
  have hw (w : List (Fin n × ℕ)) :
      evalPowerWord v w = (evalPowerWord x w, evalPowerWord y w) :=
    Prod.ext (map_evalPowerWord (MonoidHom.fst G H) v w)
      (map_evalPowerWord (MonoidHom.snd G H) v w)
  have hp (j : Fin n) : v j ^ r j ∈ generatorPrefix v j.val := by
    have he : v j ^ r j = evalPowerWord v (c.power j) := by
      rw [hw]
      exact Prod.ext (hcx.1 j) (hcy.1 j)
    rw [he]
    exact evalPowerWord_mem_generatorPrefix v _ _ (c.power_support j)
  have hn (j : Fin n) : v j ∈ normalizer (generatorPrefix v j.val : Set (G × H)) := by
    have hi : (v j)⁻¹ ∈ normalizer (generatorPrefix v j.val : Set (G × H)) := by
      apply mem_normalizer_fintype
      have hle : generatorPrefix v j.val ≤
          (generatorPrefix v j.val).comap (MulAut.conj (v j)⁻¹).toMonoidHom := by
        rw [generatorPrefix, closure_le]
        rintro _ ⟨i, hij, rfl⟩
        change MulAut.conj (v j)⁻¹ (v i) ∈ generatorPrefix v j.val
        have he : inverseFirstCommutator (v i) (v j) = evalPowerWord v (c.commutator i j) := by
          rw [hw]
          exact Prod.ext (hcx.2 i j hij) (hcy.2 i j hij)
        rw [conj_inv_eq_mul_inverseFirstCommutator, he]
        exact (generatorPrefix v j.val).mul_mem (mem_generatorPrefix v i hij)
          (evalPowerWord_mem_generatorPrefix v _ _ (c.commutator_support i j hij))
      exact fun _ hg => hle hg
    exact (normalizer _).inv_mem_iff.mp hi
  let S := closure (Set.range v)
  let z (j : Fin n) : S := ⟨v j, subset_closure (Set.mem_range_self j)⟩
  have hc : Nat.card S ≤ ∏ j, r j := by
    simpa only [generatorPrefix_full, Fin.castLE_refl] using
      card_generatorPrefix_le_prod v r hr hn hp n le_rfl
  let l : S →* G := (MonoidHom.fst G H).comp S.subtype
  let r' : S →* H := (MonoidHom.snd G H).comp S.subtype
  have hl : Function.Surjective l := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, Subgroup.range_subtype, MonoidHom.map_closure, ← Set.range_comp]
    exact hx
  have hr' : Function.Surjective r' := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, Subgroup.range_subtype, MonoidHom.map_closure, ← Set.range_comp]
    exact hy
  let le := MulEquiv.ofBijective l (hl.bijective_of_nat_card_le (hc.trans_eq hG.symm))
  let re := MulEquiv.ofBijective r' (hr'.bijective_of_nat_card_le (hc.trans_eq hH.symm))
  refine ⟨le.symm.trans re, fun j => ?_⟩
  change re (le.symm (x j)) = y j
  have hj : le (z j) = x j := rfl
  rw [← hj, le.symm_apply_apply]
  rfl

end Erdos1160.PrimePresentation
