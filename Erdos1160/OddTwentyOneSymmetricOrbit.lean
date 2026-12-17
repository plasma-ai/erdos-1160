module

public import Erdos1160.DegreeTwentyOneOrbital
public import Erdos1160.OddTwentyOneSmallSuborbit

/-!
# Sparse directed or self-paired Sylow coset orbitals
-/

@[expose] public section

namespace Erdos1160

open MulAction

local instance oddTwentyOneSymmetricOrbitPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

set_option maxHeartbeats 800000 in
/-- One sparse orbital in the primitive coset action is directed of
valency two or symmetric of valency four. -/
theorem exists_odd_twenty_one_directed_two_or_symmetric_four
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (P : Sylow 2 Q)
    (hQ : Nat.card Q = 2 ^ u * 21) (hu : 5 ≤ u) (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ x : Q ⧸ P.toSubgroup, x ≠ ((1 : Q) : Q ⧸ P.toSubgroup) ∧
      (Nat.card (MulAction.orbit P.toSubgroup x) = 2 ∨
        Nat.card (MulAction.orbit P.toSubgroup x) = 4 ∧
          (x, ((1 : Q) : Q ⧸ P.toSubgroup)) ∈
            MulAction.orbit Q (((1 : Q) : Q ⧸ P.toSubgroup), x)) := by
  let X := Q ⧸ P.toSubgroup
  let o : X := (1 : Q)
  have hTP := sylow_card_index_of_card_eq_prime_pow_mul P hQ (by decide)
  have hmax := isCoatom_sylow_two_of_nonsolvable_odd_twenty_one P hQ hu hNS hcore
  have hnormalizer : Subgroup.normalizer (P.toSubgroup : Set Q) = P.toSubgroup := by
    apply le_antisymm _ P.toSubgroup.le_normalizer
    refine (isCoatom_iff_ge_of_le.mp hmax).2 _ ?_ P.toSubgroup.le_normalizer
    intro hN
    have hbot := hcore P.toSubgroup (Subgroup.normalizer_eq_top_iff.mp hN) P.isPGroup'
    have hc : 2 ^ u = 1 := hTP.1.symm.trans (P.toSubgroup.eq_bot_iff_card.mp hbot)
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ u by omega)
    rw [pow_one, hc] at hw
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hw
  have hfixed (y : X) (hcard : Nat.card (orbit P.toSubgroup y) = 1) : y = o := by
    let : Fintype (orbit P.toSubgroup y) := Fintype.ofFinite _
    have hy : y ∈ fixedPoints P.toSubgroup X := mem_fixedPoints_iff_card_orbit_eq_one.mpr
      ((Nat.card_eq_fintype_card (α := orbit P.toSubgroup y)).symm.trans hcard)
    exact eq_one_coset_of_fixed_by_selfNormalizing P.toSubgroup hnormalizer y hy
  have hstab : stabilizer Q o = P.toSubgroup := stabilizer_quotient P.toSubgroup
  have hH : IsPGroup 2 (stabilizer Q o) := by
    rw [hstab]
    exact P.isPGroup'
  have hfixed' (y : X) (hy : Nat.card (orbit (stabilizer Q o) y) = 1) : y = o := by
    rw [hstab] at hy
    exact hfixed y hy
  obtain ⟨y, hy, hsmall⟩ := exists_directed_two_or_symmetric_four (G := Q) (X := X) o
    (P.index_eq_card.symm.trans hTP.2) hH hfixed'
  rw [hstab] at hsmall
  exact ⟨y, hy, hsmall⟩

end Erdos1160

/-- info: 'Erdos1160.exists_odd_twenty_one_directed_two_or_symmetric_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_twenty_one_directed_two_or_symmetric_four
