module

public import Erdos1160.TernaryPlaneMixedCore

/-!
# Inherited Sylow restrictions in the ternary determinant kernel
-/

@[expose] public section

namespace Erdos1160

variable {Q : Type*} [Group Q]

local instance ternaryPlaneIndexTwoPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance ternaryPlaneIndexTwoPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem trivial_normal_two_of_normal_subgroup (K : Subgroup Q) [K.Normal]
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (N : Subgroup K) (hN : N.Normal) (hNtwo : IsPGroup 2 N) : N = ⊥ := by
  let P : Sylow 2 K := Classical.choice inferInstance
  let R := P.normalCore
  have hR : IsPGroup 2 R := P.isPGroup'.to_le P.normalCore_le
  have hmap (e : K ≃* K) : R.map e.toMonoidHom ≤ R := by
    let : (R.map e.toMonoidHom).Normal := (inferInstance : R.Normal).map _ e.surjective
    exact Subgroup.normal_le_normalCore.mpr ((hR.map e.toMonoidHom).le_sylow_of_normal P)
  let : R.Characteristic := Subgroup.characteristic_iff_map_eq.mpr fun e => by
    refine le_antisymm (hmap e) ?_
    rw [Subgroup.map_equiv_eq_comap_symm' e R]
    exact Subgroup.map_le_iff_le_comap.mp (hmap e.symm)
  have hRbot : R = ⊥ := (Subgroup.map_eq_bot_iff_of_injective R K.subtype_injective).mp
    (hcore (R.map K.subtype) inferInstance (hR.map K.subtype))
  let : N.Normal := hN
  have hle : N ≤ R := Subgroup.normal_le_normalCore.mpr (hNtwo.le_sylow_of_normal P)
  exact bot_unique (hRbot ▸ hle)

variable [Finite Q]

/-- The index-two subgroup at order `432` has trivial normal binary core
and retains the nonnormal Sylow three condition. It has no normal
subgroup of order three. -/
theorem exists_order_two_hundred_sixteen_core_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two
    [Group.IsSolvable Q] (S : Sylow 3 Q) (hQ : Nat.card Q = 432)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (hS : ¬ S.toSubgroup.Normal) :
    ∃ K : Subgroup Q, K.Normal ∧ K.index = 2 ∧ Nat.card K = 216 ∧
      (∀ N : Subgroup K, N.Normal → IsPGroup 2 N → N = ⊥) ∧
      (∀ T : Sylow 3 K, ¬ T.toSubgroup.Normal) ∧
      (∀ N : Subgroup K, N.Normal → Nat.card N ≠ 3) := by
  obtain ⟨K, hKnormal, hKindex, hK⟩ :=
    exists_normal_index_two_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two S hQ hcore hS
  let : K.Normal := hKnormal
  have hKcore := trivial_normal_two_of_normal_subgroup K hcore
  have hKnon (T : Sylow 3 K) : ¬ T.toSubgroup.Normal := by
    intro hT
    let : T.toSubgroup.Characteristic := T.characteristic_of_normal hT
    let M := T.toSubgroup.map K.subtype
    let : M.Normal := inferInstance
    have hM : IsPGroup 3 M := T.isPGroup'.map K.subtype
    have hTCard : Nat.card T = 27 :=
      (sylow_card_index_of_card_eq_prime_pow_mul T
        (show Nat.card K = 3 ^ 3 * 2 ^ 3 from hK) (by decide)).1
    have hMCard : Nat.card M = 27 :=
      (Subgroup.card_map_of_injective K.subtype_injective).trans hTCard
    have hSCard : Nat.card S = 27 :=
      (sylow_card_index_of_card_eq_prime_pow_mul S
        (show Nat.card Q = 3 ^ 3 * 2 ^ 4 from hQ) (by decide)).1
    have hMS : M = S.toSubgroup := Subgroup.eq_of_le_of_card_ge (hM.le_sylow_of_normal S)
      (hSCard.trans hMCard.symm).le
    exact hS (hMS ▸ (inferInstance : M.Normal))
  let T : Sylow 3 K := Classical.choice inferInstance
  have hcases := solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases
    (u := 3) T hK hKcore (hKnon T)
  exact ⟨K, hKnormal, hKindex, hK, hKcore, hKnon, hcases.2.1⟩

end Erdos1160

/-- info: 'Erdos1160.exists_order_two_hundred_sixteen_core_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order_two_hundred_sixteen_core_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two
