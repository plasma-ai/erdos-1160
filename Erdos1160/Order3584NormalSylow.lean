module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.NormalPrime

/-!
# Normal Sylow groups at order 3584

The seven-part of the binary linear group order is at most 343 in
rank nine. This gives 58 action choices per normal binary kernel.
-/

@[expose] public section

namespace Erdos1160

local instance order3584NormalPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem factorization_glCard_seven_le_three {d : ℕ} (hd : d ≤ 9) :
    (Higman.glCard d).factorization 7 ≤ 3 := by
  rw [Higman.factorization_glCard_odd_period (p := 7) (e := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
  have hq : d / 3 ≤ 3 := by omega
  have hcheck : ∀ i : Fin 4, i.val.factorial.factorization 7 = 0 := by decide +kernel
  rw [hcheck ⟨d / 3, by omega⟩, add_zero]
  exact hq

private theorem card_sylow_seven_mulAut_order512_le {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 512) (S : Sylow 7 (MulAut P)) : Nat.card S ≤ 343 := by
  have hd : Group.rank P ≤ 9 := rank_le_of_card_two_pow P (a := 9) hP
  have hdiv := card_sylow_mulAut_dvd_gl_prime_part (by decide : 7 ≠ 2)
    (IsPGroup.of_card (p := 2) (n := 9) hP) S
  exact (Nat.le_of_dvd (pow_pos Nat.prime_seven.pos _) hdiv).trans
    (Nat.pow_le_pow_right Nat.prime_seven.pos (factorization_glCard_seven_le_three hd))

/-- At most 58 actions per binary kernel suffice at order 3584. -/
theorem normal_sylow_two_3584_le : gWith HasNormalSylowTwo 3584 ≤ 58 * g 512 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 7 9 58 (by decide)
  intro P hP
  let S : Sylow 7 (MulAut P) := default
  have hs := card_sylow_seven_mulAut_order512_le hP S
  let : Finite (MulAut P) := Finite.of_injective
    (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) := Finite.of_injective
    (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
  let C := Multiplicative (ZMod 7)
  have hC : Nat.card C = 7 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 7}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := 7)).trans hs
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = 7} + 1 by
    exact Finite.card_option]
  norm_num at hcount ⊢
  omega

/-- The normal Sylow-seven family is bounded by the standard prime-kernel count. -/
theorem normal_sylow_seven_3584_le :
    gWith (HasNormalPrime 7) 3584 ≤ 512 * g 512 :=
  normal_prime_classes_le 7 512 (by decide)

end Erdos1160

/--
info: 'Erdos1160.normal_sylow_two_3584_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_3584_le
