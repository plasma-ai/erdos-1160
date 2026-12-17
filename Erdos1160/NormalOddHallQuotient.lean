module

public import Erdos1160.NormalOddHall
public import Erdos1160.TernaryFrattini
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.IntervalCases

/-!
# The quotient order above a self-centralizing odd Hall subgroup
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

local instance normalOddHallQuotientPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance normalOddHallQuotientPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem card_quotient_eq_two_pow (H : Subgroup G) [H.Normal] {a q : ℕ}
    (hG : Nat.card G = 2 ^ a * q) (hH : Nat.card H = q) : Nat.card (G ⧸ H) = 2 ^ a := by
  have hp := H.card_eq_card_quotient_mul_card_subgroup
  rw [hG, hH] at hp
  exact Nat.eq_of_mul_eq_mul_right (hH ▸ Nat.card_pos) hp.symm

/-- With odd part nine and trivial normal 2-core, a solvable group has order at most
`2 ^ 4 * 9`. Conjugation embeds the Hall quotient into the ternary linear action. -/
theorem exponent_le_four_of_solvable_odd_nine [Group.IsSolvable G] {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 9)
    (hcore : ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥) : a ≤ 4 := by
  obtain ⟨H, hN, hH, _, hcentral⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inl rfl) hG hcore
  let : H.Normal := hN
  have hQ := card_quotient_eq_two_pow H hG hH
  obtain ⟨f, hf⟩ := exists_quotient_injective_mulAut_of_selfCentralizing H hcentral
  have hQtwo : IsPGroup 2 (G ⧸ H) := IsPGroup.of_card hQ
  have hrange := hQtwo.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨S, hS⟩ := hrange.exists_le_sylow
  let fS : G ⧸ H →* S := f.codRestrict S fun x => hS ⟨x, rfl⟩
  have hfS : Function.Injective fS := fun x y h => hf (congrArg Subtype.val h)
  have hHthree : IsPGroup 3 H := IsPGroup.of_card (n := 2) hH
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates hHthree
  have hd : d ≤ 2 := by
    have hc : Nat.card (H ⧸ frattini H) = 3 ^ d := by
      rw [Nat.card_congr e.toEquiv]
      change Nat.card (Fin d → ZMod 3) = _
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    have hdiv := (frattini H).card_quotient_dvd_card
    rw [hc, hH] at hdiv
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdiv
  obtain ⟨T, g, hg⟩ := frattini_sylow_two_gl_embedding hHthree S e
  have hgl : Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod 3)) ∣ 48 := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
    interval_cases d <;> decide +kernel
  have hdiv : 2 ^ a ∣ 48 := hQ ▸ (Subgroup.card_dvd_of_injective fS hfS).trans
    ((Subgroup.card_dvd_of_injective g hg).trans ((T : Subgroup _).card_subgroup_dvd_card.trans hgl))
  have hcop : (2 ^ a).Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left a
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (hcop.dvd_of_dvd_mul_right (show 2 ^ a ∣ 2 ^ 4 * 3 from hdiv))

/-- With odd part fifteen and trivial normal 2-core, a solvable group has order at most
`2 ^ 3 * 15`. Its Hall quotient embeds into the automorphism group of a cyclic group of order fifteen. -/
theorem exponent_le_three_of_solvable_odd_fifteen [Group.IsSolvable G] {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 15)
    (hcore : ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥) : a ≤ 3 := by
  obtain ⟨H, hN, hH, _, hcentral⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inr rfl) hG hcore
  let : H.Normal := hN
  let : IsCyclic H := isCyclic_of_card_fifteen hH
  have hc : Nat.card (MulAut H) = 2 ^ 3 := by
    rw [IsCyclic.card_mulAut, hH]
    decide +kernel
  have hd := card_quotient_dvd_card_mulAut_of_selfCentralizing H hcentral
  rw [card_quotient_eq_two_pow H hG hH, hc] at hd
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd

end Erdos1160

/-- info: 'Erdos1160.exponent_le_four_of_solvable_odd_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exponent_le_four_of_solvable_odd_nine

/-- info: 'Erdos1160.exponent_le_three_of_solvable_odd_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exponent_le_three_of_solvable_odd_fifteen
