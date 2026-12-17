module

public import Erdos1160.EightAutomorphismOrder

@[expose] public section

namespace Erdos1160

/-- The order of the automorphism group of a two-group of order at most
eight is not divisible by nine. -/
theorem nine_not_dvd_card_mulAut_of_small_two_group {K : Type*} [Group K] [Finite K]
    (hpow : IsPGroup 2 K) (hK : Nat.card K ≤ 8) : ¬ 9 ∣ Nat.card (MulAut K) := by
  by_cases he : Nat.card K = 8
  · exact nine_not_dvd_card_mulAut_order_eight he
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hpow.exists_card_eq
  have halt : a < 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (ha ▸ lt_of_le_of_ne hK he)
  have hsmall : Nat.card K ≤ 4 :=
    ha.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 2 by omega)
  have hinj : Function.Injective (MulAut.toPerm K) := by
    intro u v h
    exact MulEquiv.ext fun x => congrArg (fun e : Equiv.Perm K => e x) h
  have hdvd := Subgroup.card_dvd_of_injective (MulAut.toPerm K) hinj
  rw [Nat.card_perm] at hdvd
  intro h9
  exact (by decide : ¬ 9 ∣ Nat.factorial 4)
    (h9.trans (hdvd.trans (Nat.factorial_dvd_factorial hsmall)))

/-- info: 'Erdos1160.nine_not_dvd_card_mulAut_of_small_two_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_not_dvd_card_mulAut_of_small_two_group

end Erdos1160
