module

public import Erdos1160.Order1560ProperDivisors
public import Erdos1160.NormalPrime

import all Erdos1160.OrderThreeHundredSixtySolvableNormal
import all Erdos1160.SolvableOrderFourHundredEighty
import Erdos1160.OrderOneTwentySharp

/-!
# The nonsolvable count at order 1560

An elementary abelian normal subgroup has order two or thirteen when
the group is nonsolvable. The normal Sylow thirteen subgroup of the
order-780 quotient lifts through the order-two kernel.
-/

@[expose] public section

namespace Erdos1160

private theorem normal_thirteen_of_nonsolvable_order1560_of_solvable_normal
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1560) (hn : ¬ Group.IsSolvable G)
    (K : Subgroup G) [K.Normal] [Group.IsSolvable K] (hKb : K ≠ ⊥) : HasNormalPrime 13 G := by
  obtain ⟨N, p, r, hNn, hp, hr, hN, _⟩ :=
    exists_normal_prime_exponent_of_nontrivial_solvable_normal K hKb
  let : N.Normal := hNn
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent N := (IsPGroup.of_card hN : IsPGroup p N).isNilpotent
  have hnsQ : ¬ Group.IsSolvable (G ⧸ N) := fun hQ =>
    hn ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨inferInstance, hQ⟩)
  have hprod : Nat.card N * Nat.card (G ⧸ N) = 1560 :=
    (N.index_eq_card ▸ N.card_mul_index).trans hG
  have hNpos : 1 < Nat.card N := by
    rw [hN, ← pow_zero p]
    exact Nat.pow_lt_pow_right hp.one_lt hr
  have hQlt : Nat.card (G ⧸ N) < 1560 := by
    have hQpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right hNpos hQpos).trans_eq hprod
  have hcases := card_eq_sixty_or_one_twenty_or_seven_eighty_of_nonsolvable_proper_dvd_1560
    (hG ▸ N.card_quotient_dvd_card) hQlt hnsQ
  rcases hcases with hQ | hQ | hQ
  · rw [hQ] at hprod
    have h26 : Nat.card N = 26 := by omega
    have hpow : IsPrimePow (Nat.card N) := (isPrimePow_nat_iff _).mpr ⟨p, r, hp, hr, hN.symm⟩
    exact ((by decide +kernel : ¬ IsPrimePow 26) (h26 ▸ hpow)).elim
  · rw [hQ] at hprod
    exact ⟨N, hNn, by omega⟩
  · rw [hQ] at hprod
    have h2 : Nat.card N = 2 := by omega
    obtain ⟨T, hTn, hT⟩ := exists_normal_thirteen_of_card_order780 hQ
    have hcount (d : ℕ) (hd : d ∣ 2) (hm : d ≡ 1 [MOD 13]) : d = 1 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      change d % 13 = 1 at hm
      omega
    exact normal_prime_of_quotient_prime N (by decide : Nat.Prime 13) h2 (by decide) hcount T hTn hT

/-- Excluding the radical-free case gives at most 5760 nonsolvable groups
of order 1560. -/
theorem gWith_nonsolvable_order1560_le_of_no_radical_free
    (hno : ∀ G : FiniteGrp.{0}, Nat.card G = 1560 →
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) → False) :
    gWith (fun G => ¬ Group.IsSolvable G) 1560 ≤ 5760 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hcover : classesWith (fun G => ¬ Group.IsSolvable G) 1560 ⊆
      classesWith (HasNormalPrime 13) 1560 := by
    rintro _ ⟨G, ⟨hG, hn⟩, rfl⟩
    have hex : ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ Group.IsSolvable K := by
      by_contra h
      apply hno G hG
      intro K hK hKs
      by_contra hb
      exact h ⟨K, hK, hb, hKs⟩
    obtain ⟨K, hKn, hKb, hKs⟩ := hex
    let : K.Normal := hKn
    let : Group.IsSolvable K := hKs
    exact ⟨G, ⟨hG, normal_thirteen_of_nonsolvable_order1560_of_solvable_normal G hG hn K hKb⟩, rfl⟩
  calc
    _ ≤ gWith (HasNormalPrime 13) 1560 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ 120 * g 120 := normal_prime_classes_le 13 120 (by decide)
    _ ≤ 5760 := Nat.mul_le_mul_left 120 g_one_hundred_twenty_le_forty_eight

end Erdos1160

/--
info: 'Erdos1160.gWith_nonsolvable_order1560_le_of_no_radical_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_order1560_le_of_no_radical_free
