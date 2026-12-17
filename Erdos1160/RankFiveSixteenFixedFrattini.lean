module

public import Erdos1160.DihedralRotationConditionCount
public import Erdos1160.Order1536RankFiveFrattiniRotation
public import Erdos1160.OrderThirtyTwoFrattiniInverters
import Erdos1160.FrattiniQuotientStructure

/-!
# The two Frattini fixed-point profiles at rank five

The Frattini subgroup has order eight. With sixteen fixed elements in the
group, its fixed subgroup has order eight or two according to the moving
dimension of the binary Frattini quotient.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- The number of elements of the Frattini subgroup fixed by an automorphism. -/
noncomputable def frattiniRotationFixedCard {N : Type*} [Group N] (a : MulAut N) : ℕ :=
  Nat.card {x : frattini N // a (x : N) = (x : N)}

/-- Transport the Frattini fixed-point count under an isomorphism. -/
theorem frattiniRotationFixedCard_congr {N N' : Type*} [Group N] [Group N']
    (e : N ≃* N') (a : MulAut N) :
    frattiniRotationFixedCard (MulAut.congr e a) = frattiniRotationFixedCard a := by
  have hΦ (x : N) : x ∈ frattini N ↔ e x ∈ frattini N' := by
    constructor
    · exact fun h => frattini_le_comap_frattini_of_surjective (φ := e.toMonoidHom) e.surjective h
    · intro h
      have hv : e.symm (e x) ∈ frattini N :=
        frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective h
      simpa only [e.symm_apply_apply] using hv
  symm
  unfold frattiniRotationFixedCard
  apply Nat.card_congr ((e.toEquiv.subtypeEquiv hΦ).subtypeEquiv ?_)
  intro x
  change a (x : N) = (x : N) ↔ (MulAut.congr e a) (e (x : N)) = e (x : N)
  simp [MulAut.congr_apply]

/-- Reversing an automorphism preserves its Frattini fixed-point count. -/
theorem frattiniRotationFixedCard_inv {N : Type*} [Group N] (a : MulAut N) :
    frattiniRotationFixedCard a⁻¹ = frattiniRotationFixedCard a := by
  unfold frattiniRotationFixedCard
  apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro x
  change a.symm (x : N) = (x : N) ↔ a (x : N) = (x : N)
  rw [MulEquiv.symm_apply_eq]
  exact eq_comm

/-- A rotation with sixteen fixed points and a specified Frattini fixed count. -/
def SixteenFixedFrattiniRotation {N : Type*} [Group N] (c : ℕ) (a : MulAut N) : Prop :=
  Nat.card {x : N // a x = x} = 16 ∧ frattiniRotationFixedCard a = c

theorem sixteenFixedFrattiniRotation_congr {N N' : Type*} [Group N] [Group N']
    (e : N ≃* N') (a : MulAut N) (c : ℕ) :
    SixteenFixedFrattiniRotation c (MulAut.congr e a) ↔ SixteenFixedFrattiniRotation c a := by
  have h : Nat.card {x : N' // (MulAut.congr e a) x = x} = Nat.card {x : N // a x = x} := by
    symm
    apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
    intro x
    change a x = x ↔ (MulAut.congr e a) (e x) = e x
    simp [MulAut.congr_apply]
  unfold SixteenFixedFrattiniRotation
  rw [h, frattiniRotationFixedCard_congr]

theorem sixteenFixedFrattiniRotation_inv {N : Type*} [Group N] (a : MulAut N) (c : ℕ) :
    SixteenFixedFrattiniRotation c a⁻¹ ↔ SixteenFixedFrattiniRotation c a := by
  have h : Nat.card {x : N // a⁻¹ x = x} = Nat.card {x : N // a x = x} := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    change a.symm x = x ↔ a x = x
    rw [MulEquiv.symm_apply_eq]
    exact eq_comm
  unfold SixteenFixedFrattiniRotation
  rw [h, frattiniRotationFixedCard_inv]

/-- Changing the identification of the kernel keeps both fixed-point counts. -/
theorem sixteenFixedFrattiniRotation_changeKernel (N N' E : FiniteGrp.{0})
    (e : N' ≃* N) (c : ℕ)
    (h : HasDihedralRotationCondition N (SixteenFixedFrattiniRotation c) E) :
    HasDihedralRotationCondition N' (SixteenFixedFrattiniRotation c) E := by
  obtain ⟨S, d, hd⟩ := h
  refine ⟨changeKernel e S, DihedralLifts.withKernel d e, ?_⟩
  change SixteenFixedFrattiniRotation c ((changeKernel e S).conjAct d.rotation)
  rw [changeKernel_conjAct]
  exact (sixteenFixedFrattiniRotation_congr e.symm (S.conjAct d.rotation) c).mpr hd

/-- Equality with the order of the Frattini subgroup is equivalent to
fixing it pointwise. -/
theorem pointwise_frattini_of_fixedCard_eq {N : Type*} [Group N] [Finite N]
    (a : MulAut N) (h : frattiniRotationFixedCard a = Nat.card (frattini N)) :
    ∀ x : frattini N, a (x : N) = (x : N) := by
  intro x
  have hb := (Nat.bijective_iff_injective_and_card
    (Subtype.val : {y : frattini N // a (y : N) = (y : N)} → frattini N)).mpr
      ⟨Subtype.val_injective, h⟩
  obtain ⟨y, hy⟩ := hb.surjective x
  exact hy ▸ y.property

/-- The dimension profile of an order-three rotation at rank five. -/
theorem rank_five_sixteen_fixed_frattini_profiles {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 256) (a : MulAut N) (ha : orderOf a = 3)
    (hF : Nat.card {x : N // a x = x} = 16)
    (e : N ⧸ frattini N ≃* Multiplicative (Fin 5 → ZMod 2)) :
    let α := binaryMulAutLinearEquiv (Fin 5 → ZMod 2)
      (MulAut.congr e (frattiniQuotientMulAut N a))
    (frattiniRotationFixedCard a = 8 ∧ Module.finrank (ZMod 2) (ternaryFixed α) = 1 ∧
      Module.finrank (ZMod 2) (ternaryMoving α) = 4) ∨
    (frattiniRotationFixedCard a = 2 ∧ Module.finrank (ZMod 2) (ternaryFixed α) = 3 ∧
      Module.finrank (ZMod 2) (ternaryMoving α) = 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin 5 → ZMod 2
  let α := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut N a))
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    dsimp only [α]
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  have hne : α ≠ 1 := by
    intro h
    apply frattini_order_three_ne_one hp a ha
    apply (MulAut.congr e).injective
    apply (binaryMulAutLinearEquiv V).injective
    simpa only [map_one] using h
  have hdim : Module.finrank (ZMod 2) V = 5 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let m := Module.finrank (ZMod 2) (ternaryMoving α)
  have hsplit : d + m = 5 := (ternaryFixed_finrank_add_moving α hα).trans hdim
  have hmod := ternary_moving_finrank_eq_two_or_four α hα hne hdim.le
  change m = 2 ∨ m = 4 at hmod
  have hfc := card_binary_frattini_fixed_eq a e
  change _ = Nat.card (ternaryFixed α) at hfc
  have hcp : Nat.card {x : N ⧸ frattini N // frattiniQuotientMulAut N a x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hF, hcp] at hprod
  change 16 = frattiniRotationFixedCard a * 2 ^ d at hprod
  change (frattiniRotationFixedCard a = 8 ∧ d = 1 ∧ m = 4) ∨
    (frattiniRotationFixedCard a = 2 ∧ d = 3 ∧ m = 2)
  rcases hmod with hm | hm
  · have hd : d = 3 := by omega
    rw [hd] at hprod
    exact Or.inr ⟨by omega, hd, hm⟩
  · have hd : d = 1 := by omega
    rw [hd] at hprod
    exact Or.inl ⟨by omega, hd, hm⟩

end Erdos1160

/-- info: 'Erdos1160.rank_five_sixteen_fixed_frattini_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_five_sixteen_fixed_frattini_profiles
