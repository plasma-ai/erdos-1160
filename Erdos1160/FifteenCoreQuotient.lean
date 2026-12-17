module

public import Erdos1160.FifteenOrderDivisors

/-!
# The Sylow core quotient at odd part fifteen

For a nonsolvable group of order `2 ^ a * 15`, the Sylow 2 coset image
is nonsolvable, acts faithfully on fifteen points, and has no nontrivial
solvable normal subgroup.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

/-- A normal `p`-subgroup of a faithful transitive action of degree
coprime to `p` is trivial. -/
theorem eq_bot_of_normal_isPGroup_of_coprime_degree {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] {p : ℕ} [Fact p.Prime]
    (N : Subgroup G) [N.Normal] (hN : IsPGroup p N) (hX : ¬ p ∣ Nat.card X) :
    N = ⊥ := by
  obtain ⟨x, hx⟩ := hN.nonempty_fixed_point_of_prime_not_dvd_card X hX
  apply bot_unique
  intro n hn
  rw [Subgroup.mem_bot]
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  have hconj : g⁻¹ * n * g ∈ N := by
    simpa using (show N.Normal from inferInstance).conj_mem n hn g⁻¹
  have hfix : (g⁻¹ * n * g) • x = x :=
    mem_fixedPoints.mp hx (⟨g⁻¹ * n * g, hconj⟩ : N)
  calc
    n • (g • x) = (g * (g⁻¹ * n * g)) • x := by simp [mul_smul, mul_assoc]
    _ = g • x := by rw [mul_smul, hfix]
    _ = (1 : G) • (g • x) := (one_smul _ _).symm

local instance fifteenCorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A nonsolvable faithful transitive group of degree fifteen and odd part
fifteen has no nontrivial solvable normal subgroup. -/
theorem solvable_normal_eq_bot_of_transitive_degree_fifteen {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 15) (hX : Nat.card X = 15) (hn : ¬ Group.IsSolvable G)
    (N : Subgroup G) (hN : N.Normal) (hS : Group.IsSolvable N) : N = ⊥ := by
  let := hN
  have hQ : ¬ Group.IsSolvable (G ⧸ N) := fun h => hn
    ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hS, h⟩)
  obtain ⟨b, _, hb⟩ := exists_card_normal_two_pow_of_not_solvable_quotient N hG hQ
  exact eq_bot_of_normal_isPGroup_of_coprime_degree N (IsPGroup.of_card hb)
    (hX ▸ (by decide : ¬ 2 ∣ 15))

/-- The nonsolvable Sylow core quotient at odd part fifteen has order
`2 ^ b * 15` with `b ≤ 11`, and no nontrivial solvable normal subgroup. -/
theorem nonsolvable_sylow_core_structure_at_odd_part_fifteen
    {G : Type*} [Group G] [Finite G] {a : ℕ} (P : Sylow 2 G)
    (hG : Nat.card G = 2 ^ a * 15) (hn : ¬ Group.IsSolvable G) :
    ¬ Group.IsSolvable (G ⧸ P.normalCore) ∧
      (∀ N : Subgroup (G ⧸ P.normalCore), N.Normal → Group.IsSolvable N → N = ⊥) ∧
      (∃ b ≤ a, b ≤ 11 ∧ Nat.card (G ⧸ P.normalCore) = 2 ^ b * 15) := by
  let H := (P : Subgroup G)
  let X := G ⧸ H
  let Q := G ⧸ H.normalCore
  let : MulAction Q X := MulAction.compHom X (coreQuotientAction H)
  let : FaithfulSMul Q X := ⟨fun h => coreQuotientAction_injective H (Equiv.ext h)⟩
  let : IsPretransitive Q X := ⟨fun x y => by
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨QuotientGroup.mk' H.normalCore g, hg⟩⟩
  have hidx := (sylow_card_index_of_card_eq_prime_pow_mul P hG (by decide)).2
  have hX : Nat.card X = 15 := H.index_eq_card.symm.trans hidx
  have hnQ : ¬ Group.IsSolvable Q := fun h => hn ((isSolvable_iff_sylow_core_quotient P).2 h)
  obtain ⟨b, hba, hb, hd⟩ := exists_card_sylow_core_quotient P hG (by decide)
  have hb11 : b ≤ 11 := by
    by_contra! h
    exact (by decide : ¬ 2 ^ 12 ∣ (15 : ℕ).factorial)
      ((pow_dvd_pow _ (show 12 ≤ b by omega)).trans ((dvd_mul_right _ _).trans hd))
  exact ⟨hnQ, solvable_normal_eq_bot_of_transitive_degree_fifteen (X := X) hb hX hnQ,
    ⟨b, hba, hb11, hb⟩⟩

end Erdos1160

/-- info: 'Erdos1160.nonsolvable_sylow_core_structure_at_odd_part_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvable_sylow_core_structure_at_odd_part_fifteen
