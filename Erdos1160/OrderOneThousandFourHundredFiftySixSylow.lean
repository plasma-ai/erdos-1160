module

public import Erdos1160.FourSylowThree
public import Erdos1160.PrimeTimesSmaller

/-!
# Normal odd Sylow subgroups at order 1456

The action on eight Sylow seven subgroups has kernel of order thirteen or
twenty-six. Its characteristic Sylow thirteen subgroup is normal in the
original group.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Equiv

/-- A group of order 1456 has a normal subgroup of order seven or thirteen. -/
theorem has_normal_seven_or_thirteen_of_card_one_thousand_four_hundred_fifty_six
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1456) :
    HasNormalPrime 7 G ∨ HasNormalPrime 13 G := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 208 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 208) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 208 := (hP P).2 ▸ P.card_dvd_index
  have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    have htest : ∀ d : Fin 209, d.val ∣ 208 → d.val ≡ 1 [MOD 7] → d.val = 1 ∨ d.val = 8 := by
      decide +kernel
    exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (card_sylow_modEq_one 7 G)
  rcases hcases with h1 | h8
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 7 G)
  let K := f.ker
  let N := Subgroup.normalizer (P : Set G)
  have hKN : K ≤ N := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 7 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hN : Nat.card N = 182 := by
    have h := N.card_mul_index
    have hi : N.index = 8 := P.card_eq_index_normalizer.symm.trans h8
    rw [hi, hG] at h
    omega
  have hKd : Nat.card K ∣ 182 := hN ▸ Subgroup.card_dvd_of_le hKN
  have hKnot : ¬ 7 ∣ Nat.card K :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1)
      (by rw [h8]; decide)
  have hS : Nat.card (Perm (Sylow 7 G)) = 40320 := by
    rw [Nat.card_perm, h8]
    decide +kernel
  have hdiv : Nat.card f.range ∣ 40320 := hS ▸ f.range.card_subgroup_dvd_card
  have hRnot : ¬ 13 ∣ Nat.card f.range :=
    fun h => (by decide : ¬ 13 ∣ 40320) (h.trans hdiv)
  have h13 : Nat.Prime 13 := by decide
  have hK13 : 13 ∣ Nat.card K := by
    have hmul : 13 ∣ Nat.card K * Nat.card f.range := by
      change 13 ∣ Nat.card f.ker * Nat.card f.range
      rw [Subgroup.card_ker_mul_card_range, hG]
      decide
    exact (h13.dvd_mul.mp hmul).resolve_right hRnot
  have hKcases : Nat.card K = 13 ∨ Nat.card K = 26 := by
    have htest : ∀ k : Fin 183, k.val ∣ 182 → 13 ∣ k.val → ¬ 7 ∣ k.val →
        k.val = 13 ∨ k.val = 26 := by
      decide +kernel
    exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKd)⟩ hKd hK13 hKnot
  obtain ⟨m, hm, hK⟩ : ∃ m : ℕ, (m = 1 ∨ m = 2) ∧ Nat.card K = 13 * m := by
    rcases hKcases with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨2, Or.inr rfl, h⟩
  obtain ⟨R, hRnormal, hR⟩ :=
    exists_normal_prime_of_card_mul_of_lt h13 (by omega) (by omega) hK
  let : Fact (Nat.Prime 13) := ⟨h13⟩
  let T : Sylow 13 K := Sylow.ofCard R (by
    have hmpos : 0 < m := by omega
    have hndvd : ¬ 13 ∣ m := by
      rcases hm with hm | hm <;> rw [hm] <;> decide
    rw [hR, hK, Nat.factorization_mul h13.ne_zero hmpos.ne', Finsupp.add_apply,
      h13.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero, pow_one])
  let : R.Characteristic := T.characteristic_of_normal hRnormal
  let : K.Normal := inferInstanceAs (f.ker.Normal)
  exact Or.inr ⟨R.map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hR⟩

/--
info: 'Erdos1160.has_normal_seven_or_thirteen_of_card_one_thousand_four_hundred_fifty_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms has_normal_seven_or_thirteen_of_card_one_thousand_four_hundred_fifty_six

end Erdos1160
