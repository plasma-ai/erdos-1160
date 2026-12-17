module

public import Erdos1160.SylowCore

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
meta import Lean.Elab.Tactic.Omega

/-!
# Bounds from three conjugates of a Sylow subgroup
-/

@[expose] public section

namespace Erdos1160

/-- If a subgroup and two of its conjugates have trivial intersection,
the two corresponding cosets distinguish every element of the subgroup. -/
theorem card_subgroup_le_index_sq_of_trivial_three_conjugates
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (x y : G)
    (h : H ⊓ H.map (MulAut.conj x).toMonoidHom ⊓ H.map (MulAut.conj y).toMonoidHom = ⊥) :
    Nat.card H ≤ H.index ^ 2 := by
  let f (a : H) : (G ⧸ H) × (G ⧸ H) :=
    (↑((a : G) * x), ↑((a : G) * y))
  have hf : Function.Injective f := by
    intro a b hab
    let d := (b : G)⁻¹ * (a : G)
    have hdH : d ∈ H := H.mul_mem (H.inv_mem b.property) a.property
    have hdMap (z : G) (hz : (↑((b : G) * z) : G ⧸ H) = ↑((a : G) * z)) :
        d ∈ H.map (MulAut.conj z).toMonoidHom := by
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
      simpa only [d, mul_inv_rev, mul_assoc] using QuotientGroup.eq.mp hz
    have hd : d ∈ H ⊓ H.map (MulAut.conj x).toMonoidHom ⊓ H.map (MulAut.conj y).toMonoidHom :=
      ⟨⟨hdH, hdMap x (congrArg Prod.fst hab.symm)⟩, hdMap y (congrArg Prod.snd hab.symm)⟩
    rw [h, Subgroup.mem_bot] at hd
    exact Subtype.ext (inv_mul_eq_one.mp hd).symm
  calc
    _ ≤ Nat.card ((G ⧸ H) × (G ⧸ H)) := Nat.card_le_card_of_injective f hf
    _ = H.index ^ 2 := by rw [Nat.card_prod, ← H.index_eq_card, pow_two]

local instance binaryCoreSylowCosetBoundPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Three Sylow conjugates with trivial intersection bound the binary order
by the square of the odd part. -/
theorem two_pow_le_odd_sq_of_trivial_three_sylow_conjugates
    {G : Type*} [Group G] [Finite G] {u q : ℕ} (hG : Nat.card G = 2 ^ u * q)
    (hq : Odd q) (P : Sylow 2 G) (x y : G)
    (h : (P : Subgroup G) ⊓ P.toSubgroup.map (MulAut.conj x).toMonoidHom ⊓
      P.toSubgroup.map (MulAut.conj y).toMonoidHom = ⊥) :
    2 ^ u ≤ q ^ 2 := by
  obtain ⟨hcard, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hG hq.not_two_dvd_nat
  have hbound := card_subgroup_le_index_sq_of_trivial_three_conjugates P.toSubgroup x y h
  rwa [hcard, hindex] at hbound

/-- The binary exponent is at most twice the integer logarithm of the odd
part plus one when three Sylow conjugates have trivial intersection. -/
theorem exponent_le_two_log2_add_one_of_trivial_three_sylow_conjugates
    {G : Type*} [Group G] [Finite G] {u q : ℕ} (hG : Nat.card G = 2 ^ u * q)
    (hq : Odd q) (P : Sylow 2 G) (x y : G)
    (h : (P : Subgroup G) ⊓ P.toSubgroup.map (MulAut.conj x).toMonoidHom ⊓
      P.toSubgroup.map (MulAut.conj y).toMonoidHom = ⊥) :
    u ≤ 2 * q.log2 + 1 := by
  have hpow := two_pow_le_odd_sq_of_trivial_three_sylow_conjugates hG hq P x y h
  have hlt : q ^ 2 < 2 ^ (2 * (q.log2 + 1)) := by
    calc
      _ < (2 ^ (q.log2 + 1)) ^ 2 := Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
      _ = _ := by rw [← pow_mul, mul_comm (q.log2 + 1) 2]
  have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hpow.trans_lt hlt)
  omega

end Erdos1160

/-- info: 'Erdos1160.exponent_le_two_log2_add_one_of_trivial_three_sylow_conjugates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exponent_le_two_log2_add_one_of_trivial_three_sylow_conjugates
