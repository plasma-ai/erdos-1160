module

public import Erdos1160.OrderOneHundredSixtyEightSylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Quotients that kill the Sylow seven subgroups

If there are eight Sylow seven subgroups, their normal closure has order
divisible by fifty-six.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The normal closure of a Sylow seven subgroup has index dividing the
quotient of the group order by fifty-six. -/
theorem card_quotient_normalClosure_sylow_seven_dvd {Q : Type*} [Group Q] [Finite Q]
    [Fact (Nat.Prime 7)] (P : Sylow 7 Q) {m : ℕ} (hQ : Nat.card Q = 56 * m)
    (hm : ¬ 7 ∣ m) (hc : Nat.card (Sylow 7 Q) = 8) :
    Nat.card (Q ⧸ normalClosure (P : Set Q)) ∣ m := by
  let C := normalClosure (P : Set Q)
  have hpQ : Nat.card Q = 7 ^ 1 * (8 * m) := by
    rw [hQ]
    ring
  have hcop : ¬ 7 ∣ 8 * m := Nat.prime_seven.not_dvd_mul (by decide) hm
  have hcP : Nat.card P = 7 := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul P hpQ hcop).1
  have hall (R : Sylow 7 Q) : (R : Subgroup Q) ≤ C := by
    obtain ⟨q, hq⟩ := MulAction.exists_smul_eq Q P R
    rw [← hq, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    rintro _ ⟨z, hz, rfl⟩
    exact Subgroup.Normal.conj_mem (inferInstance : C.Normal) z (subset_normalClosure hz) q
  let f (R : Sylow 7 Q) : Sylow 7 C := R.subtype (hall R)
  have hfinj : Function.Injective f := fun _ _ h => Sylow.subtype_injective h
  have hfsurj : Function.Surjective f := by
    intro R
    obtain ⟨S, hS⟩ := R.exists_comap_subtype_eq
    refine ⟨S, Sylow.ext ?_⟩
    simpa only [f, Sylow.coe_subtype, Subgroup.comap_subtype] using hS
  have hnum : Nat.card (Sylow 7 C) = 8 :=
    (Nat.card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩)).symm.trans hc
  let R := f P
  have hR : Nat.card R = 7 := by
    change Nat.card (P.subtype (hall P)) = 7
    rw [Sylow.coe_subtype, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hall P)).toEquiv]
    exact hcP
  have h56 : 56 ∣ Nat.card C := by
    have hd : 8 ∣ R.index := hnum ▸ R.card_dvd_index
    have hp := R.card_mul_index
    rw [hR] at hp
    rw [← hp, show 56 = 7 * 8 by decide]
    exact Nat.mul_dvd_mul_left 7 hd
  obtain ⟨r, hr⟩ := h56
  have hmul := C.card_mul_index
  rw [C.index_eq_card, hr, hQ, Nat.mul_assoc] at hmul
  have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 56) hmul
  exact ⟨r, by simpa only [Nat.mul_comm] using heq.symm⟩

end Erdos1160

/-- info: 'Erdos1160.card_quotient_normalClosure_sylow_seven_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_quotient_normalClosure_sylow_seven_dvd
