module

public import Erdos1160.BinaryOddSylowAut

/-!
# Normal Sylow two groups at orders 1280 and 1792

The exact prime part of the linear group order gives at most seven
order-five action representatives and nine order-seven action
representatives per binary kernel.
-/

@[expose] public section

namespace Erdos1160

private theorem factorization_glCard_five_le_two {d : ℕ} (hd : d ≤ 8) :
    (Higman.glCard d).factorization 5 ≤ 2 := by
  rw [Higman.factorization_glCard_odd_period (p := 5) (e := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
  have hq : d / 4 ≤ 2 := by omega
  have hcheck : ∀ i : Fin 3, i.val.factorial.factorization 5 = 0 := by decide +kernel
  rw [hcheck ⟨d / 4, by omega⟩, add_zero]
  exact hq

private theorem factorization_glCard_seven_le_two {d : ℕ} (hd : d ≤ 8) :
    (Higman.glCard d).factorization 7 ≤ 2 := by
  rw [Higman.factorization_glCard_odd_period (p := 7) (e := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
  have hq : d / 3 ≤ 2 := by omega
  have hcheck : ∀ i : Fin 3, i.val.factorial.factorization 7 = 0 := by decide +kernel
  rw [hcheck ⟨d / 3, by omega⟩, add_zero]
  exact hq

private theorem card_sylow_five_or_seven_mulAut_le_prime_sq {P : Type*} [Group P] [Finite P]
    {a p : ℕ} [Fact p.Prime] (hp : p = 5 ∨ p = 7) (hP : Nat.card P = 2 ^ a)
    (ha : a ≤ 8) (S : Sylow p (MulAut P)) : Nat.card S ≤ p ^ 2 := by
  have hp' : p.Prime := Fact.out
  have hd := (rank_le_of_card_two_pow P hP).trans ha
  have hdiv := card_sylow_mulAut_dvd_gl_prime_part (by omega : p ≠ 2) (IsPGroup.of_card hP) S
  have hval : (Higman.glCard (Group.rank P)).factorization p ≤ 2 := by
    rcases hp with rfl | rfl
    · exact factorization_glCard_five_le_two hd
    · exact factorization_glCard_seven_le_two hd
  exact (Nat.le_of_dvd (pow_pos hp'.pos _) hdiv).trans (Nat.pow_le_pow_right hp'.pos hval)

/-- The order-seven part of the automorphism group order is at most 49
for a binary group of order at most 256. -/
theorem card_sylow_seven_mulAut_le_forty_nine {P : Type*} [Group P] [Finite P]
    {a : ℕ} [Fact (Nat.Prime 7)] (hP : Nat.card P = 2 ^ a)
    (ha : a ≤ 8) (S : Sylow 7 (MulAut P)) : Nat.card S ≤ 49 :=
  card_sylow_five_or_seven_mulAut_le_prime_sq (Or.inr rfl) hP ha S

/-- The order-five part of the automorphism group order is at most 25
for a binary group of order at most 256. -/
theorem card_sylow_five_mulAut_le_twenty_five {P : Type*} [Group P] [Finite P]
    {a : ℕ} [Fact (Nat.Prime 5)] (hP : Nat.card P = 2 ^ a)
    (ha : a ≤ 8) (S : Sylow 5 (MulAut P)) : Nat.card S ≤ 25 :=
  card_sylow_five_or_seven_mulAut_le_prime_sq (Or.inl rfl) hP ha S

private theorem normal_sylow_two_five_or_seven_classes_le {p : ℕ} (hp : p = 5 ∨ p = 7) :
    gWith HasNormalSylowTwo (p * 256) ≤ (p + 2) * g 256 := by
  let : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  apply normal_sylow_two_prime_classes_le_of_representatives p 8 (p + 2) (by omega)
  intro P hP
  let S : Sylow p (MulAut P) := default
  have hs := card_sylow_five_or_seven_mulAut_le_prime_sq hp hP (by decide) S
  let : Finite (MulAut P) := Finite.of_injective
    (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) := Finite.of_injective
    (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
  let C := Multiplicative (ZMod p)
  have hC : Nat.card C = p := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = p}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := p)).trans hs
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = p} + 1 by
    exact Finite.card_option]
  rcases hp with rfl | rfl <;> norm_num at hcount ⊢ <;> omega

/-- At most seven actions per binary kernel are needed at order 1280. -/
theorem normal_sylow_two_1280_le : gWith HasNormalSylowTwo 1280 ≤ 7 * g 256 :=
  normal_sylow_two_five_or_seven_classes_le (Or.inl rfl)

/-- At most nine actions per binary kernel are needed at order 1792. -/
theorem normal_sylow_two_1792_le : gWith HasNormalSylowTwo 1792 ≤ 9 * g 256 :=
  normal_sylow_two_five_or_seven_classes_le (Or.inr rfl)

end Erdos1160

/-- info: 'Erdos1160.card_sylow_seven_mulAut_le_forty_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_seven_mulAut_le_forty_nine

/-- info: 'Erdos1160.card_sylow_five_mulAut_le_twenty_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_five_mulAut_le_twenty_five

/-- info: 'Erdos1160.normal_sylow_two_1280_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_1280_le

/-- info: 'Erdos1160.normal_sylow_two_1792_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_1792_le
