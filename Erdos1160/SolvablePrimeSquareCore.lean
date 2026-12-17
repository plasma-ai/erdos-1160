module

public import Erdos1160.CyclicSylowCoreNormal
public import Erdos1160.SolvablePrimePowerCore

/-!
# Normal odd Sylow subgroups in solvable core quotients at prime square
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]

/-- When the odd part is `p^e` with `e ≤ 2`, the Sylow two-core quotient
of a solvable group has a normal Sylow `p` subgroup. -/
theorem exists_normal_sylow_of_solvable_prime_square_core_quotient {p a e : ℕ} [Fact p.Prime]
    (P : Sylow 2 G) (hp2 : p ≠ 2) (he : e ≤ 2) (hG : Nat.card G = 2 ^ a * p ^ e) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ^ e ∧
      ∃ S : Sylow p (G ⧸ P.normalCore), S.toSubgroup.Normal := by
  have hp : p.Prime := Fact.out
  obtain ⟨b, hb, hQ, S, r, hre, hR, hcentral⟩ :=
    exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient P hp2 hG
  refine ⟨b, hb, hQ, S, ?_⟩
  by_cases hr : r = e
  · have hnodiv : ¬ p ∣ 2 ^ b := fun hd =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
    have hS := (sylow_card_index_of_card_eq_prime_pow_mul S
      (hQ.trans (mul_comm _ _)) hnodiv).1
    have hRS : S.normalCore = S.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge S.normalCore_le (by rw [hS, hR, hr])
    exact hRS ▸ (inferInstance : S.normalCore.Normal)
  have hcyc : IsCyclic S.normalCore := by
    have hsmall : r = 0 ∨ r = 1 := by omega
    rcases hsmall with rfl | rfl
    · exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨1, by simp [hR]⟩
    · exact isCyclic_of_prime_card (p := p) (by simpa only [pow_one] using hR)
  exact sylow_normal_of_isCyclic_normalCore_of_centralizer_le S hcyc hcentral

end Erdos1160

/-- info: 'Erdos1160.exists_normal_sylow_of_solvable_prime_square_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_sylow_of_solvable_prime_square_core_quotient
