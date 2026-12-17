module

public import Erdos1160.FrattiniBinaryFixedRestriction
public import Erdos1160.FiniteModuleSummandCensus
public import Erdos1160.FixedSylowOuterFrattini

/-! # Binary kernel outer actions with a prescribed Sylow restriction -/

@[expose] public section

namespace Erdos1160

theorem card_binary_aut_fixed_restriction_le {G V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (P : Subgroup G) (ho : Odd P.index)
    (ρ : P →* MulAut (Multiplicative V)) :
    Nat.card {φ : G →* MulAut (Multiplicative V) // φ.comp P.subtype = ρ} ≤
      Nat.card V ^ P.index * Nat.card (MulAut (Multiplicative V)) := by
  apply card_binary_aut_fixed_restriction_le_of_summand_count P ho ρ
  intro W _ _ _ J _ S _ _ hs hd
  let R := MonoidAlgebra (ZMod 2) G
  apply card_pairwise_nonisomorphic_linear_retracts_le (R := R) (ModuleCat.of R W) (fun j => ModuleCat.of R (S j)) _ hd
  intro j
  obtain ⟨i, r, he⟩ := hs j
  exact ⟨i, r, fun x => LinearMap.congr_fun he x⟩

/-- At a fixed subgroup of odd index, the quadratic exponent is uniform in the quotient. -/
theorem card_outer_hom_fixed_restriction_le_one_square {G N : Type} [Group G] [Finite G]
    [Group N] [Finite N] {r : ℕ} (hN : Nat.card N = 2 ^ r) (P : Subgroup G) (ho : Odd P.index)
    (ρ : P →* MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) :
    Nat.card {φ : G →* MulAut N ⧸ (MulAut.conj : N →* MulAut N).range // φ.comp P.subtype = ρ} ≤
      2 ^ (r ^ 2 + P.index * r) := by
  let hp := IsPGroup.of_card (n := r) hN
  let d := Group.rank N
  have hd : d ≤ r := rank_le_of_card_two_pow N hN
  have hl := card_hom_fixed_frattini_restriction_le_of_linear hN P (card_binary_aut_fixed_restriction_le P ho)
    ((outerFrattiniAction N hp).comp ρ)
  apply (card_outer_hom_fixed_restriction_le_frattini P ho hp hN ρ).trans
  apply (Nat.mul_le_mul_right _ hl).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change P.index * d + d ^ 2 + d * (r - d) ≤ r ^ 2 + P.index * r
  calc
    _ = P.index * d + d * r := by rw [pow_two, add_assoc, ← mul_add, Nat.add_sub_of_le hd]
    _ ≤ P.index * r + r * r := Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_right _ hd)
    _ = _ := by rw [pow_two, add_comm]

end Erdos1160
