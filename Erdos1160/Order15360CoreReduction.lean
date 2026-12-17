module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.Order1920CoreQuotientCount

import Erdos1160.SolvableOddCoreGenerators

/-!
# The Sylow cases at order 15360

Outside the normal Sylow and nonsolvable families, the binary core has
order 512, 256, or 128. Its quotient has a normal Hall subgroup of order
fifteen and has no nontrivial normal two-subgroup.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- A mixed order-15360 group with binary core quotient of order `2 ^ b * 15`. -/
def Order15360MixedCore (b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - b) ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 ∧
      (Group.IsSolvable Q ∧ ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥) ∧
      Order1920CoreExtension N Q E

/-- A solvable order-15360 group with neither an odd normal Sylow subgroup nor
a normal Sylow two subgroup lies in one of the three binary core families. -/
theorem order15360_mixed_core_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 15360)
    (hs : Group.IsSolvable G) (hthree : ¬ HasNormalPrime 3 G) (hfive : ¬ HasNormalPrime 5 G)
    (htwo : ¬ HasNormalSylowTwo G) : ∃ b, 1 ≤ b ∧ b ≤ 3 ∧ Order15360MixedCore b G := by
  let : Group.IsSolvable G := hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  let K := P.normalCore
  let Q := FiniteGrp.of (G ⧸ K)
  obtain ⟨b, hb10, hQ, hb3⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P
    (a := 10) (Or.inr rfl) hG
  have hK : Nat.card K = 2 ^ (10 - b) := by
    have hcard := K.card_mul_index
    rw [K.index_eq_card, hQ, hG] at hcard
    have hpow : 2 ^ (10 - b) * (2 ^ b * 15) = 15360 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb10]
      decide
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hcard.trans hpow.symm)
  have hb1 : 1 ≤ b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 10) (k := 15) hG
      (by decide)).1
    have hKP : K = P.toSubgroup := Subgroup.eq_of_le_of_card_ge P.normalCore_le (by
      rw [hPcard, hK, hb0, Nat.sub_zero])
    exact htwo ⟨P, hKP ▸ inferInstanceAs K.Normal⟩
  have hQs : Group.IsSolvable (G ⧸ P.normalCore) := (isSolvable_iff_sylow_core_quotient P).mp hs
  let : Group.IsSolvable (G ⧸ P.normalCore) := hQs
  have hfree (N : Subgroup (G ⧸ P.normalCore)) (hN : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ :=
    @normal_pgroup_eq_bot_sylowCore_quotient _ _ 2 _ P N hN hp
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inr rfl) hQ hfree
  exact ⟨b, hb1, hb3, FiniteGrp.of K, hK, Q, hQ, ⟨hQs, hfree⟩, hthree, hfive,
    ⟨H, hHn, hH⟩, ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩

end Erdos1160
