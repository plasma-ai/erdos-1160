module

public import Erdos1160.SylowCore

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sylow three and Sylow thirteen incidences at order 1560

Counting the pairs for which the Sylow three subgroup normalizes the
Sylow thirteen subgroup determines the number of Sylow three subgroups.
-/

@[expose] public section

open MulAction
open scoped BigOperators Pointwise

namespace Erdos1160

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
private theorem smul_fixed_of_sylow_three_fixed (g : G) (L : Sylow 3 G) {P : Sylow 13 G}
    (hP : P ∈ fixedPoints L (Sylow 13 G)) :
    g • P ∈ fixedPoints (g • L : Sylow 3 G) (Sylow 13 G) := by
  apply mem_fixedPoints.mpr
  intro y
  have hy : (y : G) ∈ ((g • L : Sylow 3 G) : Set G) := y.property
  rw [Sylow.coe_smul] at hy
  obtain ⟨x, hx, hxy⟩ := Set.mem_smul_set.mp hy
  change g * x * g⁻¹ = (y : G) at hxy
  change (y : G) • (g • P) = g • P
  rw [← mul_smul, ← hxy, inv_mul_cancel_right, mul_smul]
  exact congrArg (g • ·) (mem_fixedPoints.mp hP ⟨x, hx⟩)

private theorem card_fixedPoints_sylow_three_eq [Fact (Nat.Prime 3)] (L R : Sylow 3 G) :
    Nat.card (fixedPoints R (Sylow 13 G)) = Nat.card (fixedPoints L (Sylow 13 G)) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G L R
  subst R
  let e : Sylow 13 G ≃ Sylow 13 G := MulAction.toPerm g
  have he (P : Sylow 13 G) :
      P ∈ fixedPoints L (Sylow 13 G) ↔ e P ∈ fixedPoints (g • L : Sylow 3 G) (Sylow 13 G) := by
    change P ∈ fixedPoints L (Sylow 13 G) ↔ g • P ∈ fixedPoints (g • L : Sylow 3 G) (Sylow 13 G)
    refine ⟨smul_fixed_of_sylow_three_fixed g L, fun h => ?_⟩
    have h' := smul_fixed_of_sylow_three_fixed g⁻¹ (g • L) h
    have hL : g⁻¹ • (g • L) = L := inv_smul_smul g L
    rw [hL, inv_smul_smul] at h'
    exact h'
  exact (Nat.card_congr (e.subtypeEquiv he)).symm

/-- Four fixed Sylow thirteen subgroups per Sylow three subgroup give 130
Sylow three subgroups when each normalizer contains thirteen of them. -/
theorem order1560_card_sylow_three_of_four_fixedPoints [Fact (Nat.Prime 3)]
    [Fact (Nat.Prime 13)] (hG : Nat.card G = 1560) (h13 : Nat.card (Sylow 13 G) = 40)
    (hN : ∀ P : Sylow 13 G, Nat.card (Subgroup.normalizer (P : Set G)) = 39)
    (hC : ∀ P : Sylow 13 G, Nat.card (Sylow 3 (Subgroup.normalizer (P : Set G))) = 13)
    (L : Sylow 3 G) (hfour : Nat.card (fixedPoints L (Sylow 13 G)) = 4) :
    Nat.card (Sylow 3 G) = 130 := by
  classical
  let H (P : Sylow 13 G) := Subgroup.normalizer (P : Set G)
  let A (P : Sylow 13 G) := {R : Sylow 3 G // (R : Subgroup G) ≤ H P}
  let B (R : Sylow 3 G) := {P : Sylow 13 G // (R : Subgroup G) ≤ H P}
  let column (P : Sylow 13 G) : Sylow 3 (H P) ≃ A P :=
    let lift (R : Sylow 3 (H P)) : Sylow 3 G :=
      Sylow.ofCard ((R : Subgroup (H P)).map (H P).subtype) (by
        rw [Subgroup.card_map_of_injective (H P).subtype_injective, hG,
          show (1560 : ℕ).factorization 3 = 1 by decide +kernel]
        exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 13)
          (hN P) (by decide)).1)
    { toFun := fun R => ⟨lift R, Subgroup.map_subtype_le (R : Subgroup (H P))⟩
      invFun := fun R => R.1.subtype R.2
      left_inv := fun R => Sylow.ext
        (Subgroup.comap_map_eq_self_of_injective (H P).subtype_injective (R : Subgroup (H P)))
      right_inv := fun R => Subtype.ext (Sylow.ext (Subgroup.map_subgroupOf_eq_of_le R.2)) }
  let swap : (Σ P : Sylow 13 G, A P) ≃ Σ R : Sylow 3 G, B R :=
    { toFun := fun ⟨P, R⟩ => ⟨R.1, P, R.2⟩
      invFun := fun ⟨R, P⟩ => ⟨P.1, R, P.2⟩
      left_inv := by rintro ⟨P, R, h⟩; rfl
      right_inv := by rintro ⟨R, P, h⟩; rfl }
  let row (R : Sylow 3 G) : B R ≃ fixedPoints R (Sylow 13 G) :=
    Equiv.subtypeEquivRight fun _ => ((R : Subgroup G).sylow_mem_fixedPoints_iff).symm
  let e := (Equiv.sigmaCongrRight column).trans (swap.trans (Equiv.sigmaCongrRight row))
  let : Fintype (Sylow 13 G) := Fintype.ofFinite _
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  have hleft : Nat.card (Σ P : Sylow 13 G, Sylow 3 (H P)) = 40 * 13 := by
    rw [Nat.card_sigma]
    simp only [show ∀ P : Sylow 13 G, Nat.card (Sylow 3 (H P)) = 13 from hC,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    exact congrArg (· * 13) h13
  have hrow (R : Sylow 3 G) : Nat.card (fixedPoints R (Sylow 13 G)) = 4 :=
    (card_fixedPoints_sylow_three_eq L R).trans hfour
  have hright : Nat.card (Σ R : Sylow 3 G, fixedPoints R (Sylow 13 G)) =
      Nat.card (Sylow 3 G) * 4 := by
    rw [Nat.card_sigma]
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    rfl
  have h := hleft.symm.trans ((Nat.card_congr e).trans hright)
  omega

end Erdos1160

/-- info: 'Erdos1160.order1560_card_sylow_three_of_four_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1560_card_sylow_three_of_four_fixedPoints
