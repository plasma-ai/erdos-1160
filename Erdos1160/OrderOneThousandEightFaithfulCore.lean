module

public import Erdos1160.OrderOneThousandEightReduction

import all Erdos1160.OrderOneThousandEightCounts

/-!
# Faithfulness rules out small normal subgroups at order 1008

If a normal subgroup has no automorphism of order seven, it centralizes
every Sylow seven subgroup and acts trivially on the Sylow set.
-/

@[expose] public section

namespace Erdos1160

private theorem normal_subgroup_eq_bot_of_faithful_seven_action
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1008) (h : HasFaithfulThirtySixSylowSeven G)
    (K : Subgroup G) [K.Normal] (hAut : ¬ 7 ∣ Nat.card (MulAut K)) : K = ⊥ := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Finite (MulAut K) := Finite.of_injective
    (fun e : MulAut K => (e : K → K)) DFunLike.coe_injective
  apply le_bot_iff.mp
  intro x hx
  have hxK : x ∈ (MulAction.toPermHom G (Sylow 7 G)).ker := by
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro P
    change x • P = P
    apply Sylow.smul_eq_iff_mem_normalizer.mpr
    apply Subgroup.centralizer_le_normalizer (P : Set G)
    apply Subgroup.mem_centralizer_iff.mpr
    intro p hp
    let a : P →* MulAut K := MulAut.conjNormal.comp P.toSubgroup.subtype
    have hP : Nat.card P = 7 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
    have he := congrArg (fun u : MulAut K => (u ⟨x, hx⟩ : G))
      (hom_eq_one_from_order_seven hP hAut a ⟨p, hp⟩)
    change ((MulAut.conjNormal (H := K) p) ⟨x, hx⟩ : G) = x at he
    rw [MulAut.conjNormal_apply] at he
    exact mul_inv_eq_iff_eq_mul.mp he
  rw [h.2] at hxK
  exact hxK

/-- The faithful Sylow seven action excludes normal subgroups of orders
two, three, four, and nine. -/
theorem no_small_normal_subgroups_of_faithful_seven_order_one_thousand_eight
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1008) (h : HasFaithfulThirtySixSylowSeven G)
    (K : Subgroup G) [K.Normal] :
    Nat.card K ≠ 2 ∧ Nat.card K ≠ 3 ∧ Nat.card K ≠ 4 ∧ Nat.card K ≠ 9 := by
  have hb (hK : Nat.card K ≠ 1) (hAut : ¬ 7 ∣ Nat.card (MulAut K)) : False := by
    have hbot := normal_subgroup_eq_bot_of_faithful_seven_action G hG h K hAut
    exact hK ((Subgroup.eq_bot_iff_card K).mp hbot)
  have hp {p : ℕ} (hp : p.Prime) (hle : p ≤ 3) (hK : Nat.card K = p) : False := by
    let : Fact p.Prime := ⟨hp⟩
    let : IsCyclic K := isCyclic_of_prime_card hK
    apply hb (fun he => hp.ne_one (hK.symm.trans he))
    rw [IsCyclic.card_mulAut, hK, Nat.totient_prime hp]
    intro hd
    have hle' := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    omega
  refine ⟨hp Nat.prime_two (by decide), hp Nat.prime_three (by decide), ?_, ?_⟩
  · intro hK
    apply hb (by omega)
    exact fun hd => (by decide : ¬ 7 ∣ 6) (hd.trans (card_mulAut_prime_square_dvd Nat.prime_two hK))
  · intro hK
    apply hb (by omega)
    exact fun hd => (by decide : ¬ 7 ∣ 48) (hd.trans (card_mulAut_prime_square_dvd Nat.prime_three hK))

end Erdos1160

/-- info: 'Erdos1160.no_small_normal_subgroups_of_faithful_seven_order_one_thousand_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.no_small_normal_subgroups_of_faithful_seven_order_one_thousand_eight
