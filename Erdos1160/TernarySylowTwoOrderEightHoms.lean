module

public import Erdos1160.OrderEightActionCount
import all Erdos1160.OrderEightActionCount
public import Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoBlocks
import all Erdos1160.TernaryOrderEightCertificate
import Mathlib.Tactic.FinCases

/-!
# Counting the order-eight actions in the ternary Sylow two models
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

private abbrev Code := Fin 8 × Bool

private local instance (i : Fin 5) : DecidableEq (OrderEightParent i) :=
  inferInstanceAs (DecidableEq (Fin 8))

private def codePow (a : Code) : ℕ → Code
  | 0 => (0, false)
  | n + 1 => codeMul (codePow a n) a

private theorem decode_one : codeEquiv (0, false) = 1 := Subtype.ext (Units.ext coe_code_zero)

private theorem decode_mul (a b : Code) :
    codeEquiv (codeMul a b) = codeEquiv a * codeEquiv b :=
  Subtype.ext (codeUnit_mul a b).symm

private theorem decode_pow (a : Code) (n : ℕ) :
    codeEquiv (codePow a n) = codeEquiv a ^ n := by
  induction n with
  | zero => exact decode_one
  | succ n ih => rw [codePow, decode_mul, ih, pow_succ]

private def codeWord (i : Fin 5) (t : Fin 3 → Code) (x : OrderEightParent i) : Code :=
  codeMul (codePow (t 2) (orderEightExp i x 2))
    (codeMul (codePow (t 1) (orderEightExp i x 1)) (codePow (t 0) (orderEightExp i x 0)))

private def admissible (i : Fin 5) (t : Fin 3 → Code) : Prop :=
  (∀ j : Fin 3, codePow (t j) (orderEightGenOrder i j) = (0, false)) ∧
    ∀ x y : Fin 8, codeWord i t (parentMul i x y) = codeMul (codeWord i t x) (codeWord i t y)

private instance (i : Fin 5) (t : Fin 3 → Code) : Decidable (admissible i t) := by
  unfold admissible
  infer_instance

private def twoCounts : Fin 5 → ℕ := ![16, 40, 120, 36, 52]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem card_admissible (i : Fin 5) :
    Nat.card {t : Fin 3 → Code // admissible i t} = twoCounts i := by
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> decide +kernel

private theorem card_homs_ternaryTwoSubgroup_le (i : Fin 5) :
    Nat.card (OrderEightParent i →* ternaryTwoSubgroup) ≤ twoCounts i := by
  let tuple (f : OrderEightParent i →* ternaryTwoSubgroup) (j : Fin 3) :=
    codeEquiv.symm (f (orderEightGen i j))
  have hword (f : OrderEightParent i →* ternaryTwoSubgroup) (x : OrderEightParent i) :
      codeEquiv (codeWord i (tuple f) x) = f x := by
    conv_rhs => rw [orderEight_gen_factorization i x]
    simp only [codeWord, decode_mul, decode_pow, tuple, Equiv.apply_symm_apply, map_mul, map_pow]
  have hvalid (f : OrderEightParent i →* ternaryTwoSubgroup) : admissible i (tuple f) := by
    refine ⟨fun j => codeEquiv.injective ?_, fun x y => codeEquiv.injective ?_⟩
    · rw [decode_pow, decode_one]
      change (codeEquiv (codeEquiv.symm (f (orderEightGen i j)))) ^ _ = 1
      rw [Equiv.apply_symm_apply, ← map_pow, orderEight_gen_order_pow, map_one]
    · let x' : OrderEightParent i := x
      let y' : OrderEightParent i := y
      rw [decode_mul]
      exact (hword f (x' * y')).trans ((f.map_mul x' y').trans
        (congrArg₂ (· * ·) (hword f x').symm (hword f y').symm))
  let encode (f : OrderEightParent i →* ternaryTwoSubgroup) :
      {t : Fin 3 → Code // admissible i t} := ⟨tuple f, hvalid f⟩
  refine (Nat.card_le_card_of_injective encode ?_).trans_eq (card_admissible i)
  intro f g h
  apply MonoidHom.ext
  intro x
  have ht : tuple f = tuple g := congrArg Subtype.val h
  rw [← hword f x, ← hword g x, ht]

private theorem card_homs_le_of_target_injective {A B C : Type*} [Group A] [Group B] [Group C]
    [Finite A] [Finite C] (f : B →* C) (hf : Function.Injective f) :
    Nat.card (A →* B) ≤ Nat.card (A →* C) := by
  let : Finite (A →* C) :=
    Finite.of_injective (fun u : A →* C => (u : A → C)) DFunLike.coe_injective
  exact Nat.card_le_card_of_injective (fun u : A →* B => f.comp u)
    (fun u v h => MonoidHom.ext fun x => hf (DFunLike.congr_fun h x))

private abbrev ThreeSubgroup := ternaryThreeSubgroup ternaryTwoSubgroup

private theorem threeSubgroup_sylow : ∃ P : Sylow 2 (GL (Fin 3) (ZMod 3)),
    ThreeSubgroup = P.toSubgroup := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS : Nat.card ThreeSubgroup = 32 := card_ternaryThreeSubgroup _ card_ternaryTwoSubgroup
  have hp : IsPGroup 2 ThreeSubgroup := IsPGroup.of_card (n := 5) hS
  have hL : Nat.card (GL (Fin 3) (ZMod 3)) = 11232 := by
    exact (Matrix.card_GL_field (𝔽 := ZMod 3) 3).trans (by decide +kernel)
  have hindex : ThreeSubgroup.index = 351 := by
    have h := ThreeSubgroup.card_mul_index
    rw [hS, hL] at h
    omega
  exact ⟨hp.toSylow (by rw [hindex]; decide), rfl⟩

private theorem twoSubgroup_sylow : ∃ P : Sylow 2 (GL (Fin 2) (ZMod 3)),
    ternaryTwoSubgroup = P.toSubgroup := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 ternaryTwoSubgroup := IsPGroup.of_card (n := 4) card_ternaryTwoSubgroup
  have hL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
    exact (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by decide +kernel)
  have hindex : ternaryTwoSubgroup.index = 3 := by
    have h := ternaryTwoSubgroup.card_mul_index
    rw [card_ternaryTwoSubgroup, hL] at h
    omega
  exact ⟨hp.toSylow (by rw [hindex]; decide), rfl⟩

private def threeCounts : Fin 5 → ℕ := ![32, 160, 960, 144, 208]

private theorem card_homs_ThreeSubgroup_le (i : Fin 5) :
    Nat.card (OrderEightParent i →* ThreeSubgroup) ≤ threeCounts i := by
  let e := (threeEquiv ternaryTwoSubgroup).symm
  let (X : Type) [Group X] [Finite X] : Finite (OrderEightParent i →* X) :=
    Finite.of_injective (fun u : OrderEightParent i →* X => (u : OrderEightParent i → X))
      DFunLike.coe_injective
  have hprod : Nat.card (OrderEightParent i →* ThreeSubgroup) ≤
      Nat.card ((OrderEightParent i →* ternaryTwoSubgroup) × (OrderEightParent i →* (ZMod 3)ˣ)) := by
    let f (u : OrderEightParent i →* ThreeSubgroup) :=
      ((MonoidHom.fst _ _).comp (e.toMonoidHom.comp u), (MonoidHom.snd _ _).comp (e.toMonoidHom.comp u))
    refine Nat.card_le_card_of_injective f ?_
    intro u v h
    apply MonoidHom.ext
    intro x
    apply e.injective
    exact Prod.ext (DFunLike.congr_fun (congrArg Prod.fst h) x)
      (DFunLike.congr_fun (congrArg Prod.snd h) x)
  have htwo : Nat.card (OrderEightParent i →* (ZMod 3)ˣ) ≤ (![2, 4, 8, 4, 4] : Fin 5 → ℕ) i := by
    have hsq : Nat.card {u : (ZMod 3)ˣ // u ^ 2 = 1} ≤ 2 :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq card_ternaryUnits
    fin_cases i
    · exact card_cyclic_model_homs_le.trans_eq card_ternaryUnits
    · exact (card_two_generator_model_invol_homs_le (by decide +kernel) (by decide +kernel)).trans
        (Nat.mul_le_mul card_ternaryUnits.le hsq)
    · exact card_elementary_model_homs_le.trans (Nat.pow_le_pow_left hsq 3)
    · exact (card_two_generator_model_invol_homs_le (by decide +kernel) (by decide +kernel)).trans
        (Nat.mul_le_mul card_ternaryUnits.le hsq)
    · exact (card_two_generator_model_homs_le (by decide +kernel)).trans
        (Nat.pow_le_pow_left card_ternaryUnits.le 2)
  rw [Nat.card_prod] at hprod
  exact (hprod.trans (Nat.mul_le_mul (card_homs_ternaryTwoSubgroup_le i) htwo)).trans_eq
    (by fin_cases i <;> decide)

/-- The five order-eight source tables give at most 264 actions into a
Sylow two subgroup of the ternary general linear group in dimension two. -/
theorem card_order_eight_homs_ternary_two_le
    (S : Sylow 2 (GL (Fin 2) (ZMod 3))) :
    (∑ i : Fin 5, Nat.card (OrderEightParent i →* S)) ≤ 264 := by
  obtain ⟨P, hP⟩ := twoSubgroup_sylow
  calc
    _ ≤ ∑ i : Fin 5, Nat.card (OrderEightParent i →* P) := Finset.sum_le_sum fun _ _ =>
      card_homs_le_of_target_injective (S.equiv P).toMonoidHom (S.equiv P).injective
    _ ≤ ∑ i : Fin 5, twoCounts i := Finset.sum_le_sum fun i _ =>
      hP ▸ card_homs_ternaryTwoSubgroup_le i
    _ = 264 := by decide

/-- The five order-eight source tables give at most 1,504 actions into a
Sylow two subgroup of the ternary general linear group in dimension three. -/
theorem card_order_eight_homs_ternary_three_le
    (S : Sylow 2 (GL (Fin 3) (ZMod 3))) :
    (∑ i : Fin 5, Nat.card (OrderEightParent i →* S)) ≤ 1504 := by
  obtain ⟨P, hP⟩ := threeSubgroup_sylow
  calc
    _ ≤ ∑ i : Fin 5, Nat.card (OrderEightParent i →* P) := Finset.sum_le_sum fun _ _ =>
      card_homs_le_of_target_injective (S.equiv P).toMonoidHom (S.equiv P).injective
    _ ≤ ∑ i : Fin 5, threeCounts i := Finset.sum_le_sum fun i _ =>
      hP ▸ card_homs_ThreeSubgroup_le i
    _ = 1504 := by decide

end Erdos1160
