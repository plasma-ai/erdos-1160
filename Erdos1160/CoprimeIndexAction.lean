module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup

/-!
# Transitive actions of coprime index

A normal subgroup whose index is coprime to the degree inherits
transitivity. Stabilizer orders follow from the index formula.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos1160

variable {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]

/-- A normal subgroup of coprime index is transitive in the original action. -/
theorem isPretransitive_of_normal_coprime_index (H : Subgroup G) [H.Normal]
    (hcop : H.index.Coprime (Nat.card X)) : MulAction.IsPretransitive H X := by
  constructor
  intro x y
  let K := MulAction.stabilizer G x
  have hK : K.index = Nat.card X := MulAction.index_stabilizer_of_transitive G x
  have htop : H ⊔ K = ⊤ := Subgroup.index_eq_one.mp (Nat.dvd_one.mp (by
    rw [← hcop]
    exact Nat.dvd_gcd (Subgroup.index_dvd_of_le le_sup_left)
      (hK ▸ Subgroup.index_dvd_of_le le_sup_right)))
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
  have hmem : g ∈ (↑(H ⊔ K) : Set G) := htop ▸ Subgroup.mem_top g
  rw [Subgroup.normal_mul] at hmem
  obtain ⟨h, hh, k, hk, rfl⟩ := hmem
  refine ⟨⟨h, hh⟩, ?_⟩
  change h • x = y
  simpa only [mul_smul, (show k • x = x from hk)] using hg

/-- In a transitive action of degree equal to the complementary factor
in the group order, the point stabilizers are p-groups. -/
theorem isPGroup_stabilizer_of_card_eq_prime_pow_mul [Finite X] {p a : ℕ}
    (hG : Nat.card G = p ^ a * Nat.card X) (x : X) :
    IsPGroup p (MulAction.stabilizer G x) := by
  have h := (MulAction.stabilizer G x).card_mul_index
  rw [MulAction.index_stabilizer_of_transitive G x, hG] at h
  let : Nonempty X := ⟨x⟩
  exact IsPGroup.of_card (Nat.eq_of_mul_eq_mul_right Nat.card_pos h)

end Erdos1160

/-- info: 'Erdos1160.isPretransitive_of_normal_coprime_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isPretransitive_of_normal_coprime_index

/-- info: 'Erdos1160.isPGroup_stabilizer_of_card_eq_prime_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isPGroup_stabilizer_of_card_eq_prime_pow_mul
