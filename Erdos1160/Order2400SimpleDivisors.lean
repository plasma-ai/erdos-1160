module

public import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.FifteenRadicalFree
import Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.Order1260SimpleDivisors

/-!
# Nonsolvable simple divisor orders of 2400

The odd-part-fifteen theorem handles the divisors of 480. The divisors with
a Sylow subgroup of order twenty-five satisfy the small-proper-subgroup criterion.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem card_eq_sixty_of_simple_dvd_480 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 480) : Nat.card G = 60 := by
  have hrad (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
    let : N.Normal := hn
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right fun ht => ?_
    let : Group.IsSolvable (⊤ : Subgroup G) := ht ▸ hs
    exact hns (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
      (Subgroup.topEquiv (G := G)).surjective)
  obtain ⟨a, _, ha⟩ := exists_card_two_pow_mul_fifteen_of_dvd_of_not_solvable (a := 5) hd hns
  rcases nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen ha hns hrad
      with e | e
  · rw [Nat.card_congr (Classical.choice e).toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    decide
  · let e := Classical.choice e
    have hcard : Nat.card G = 120 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
      decide
    let t := Equiv.swap (0 : Fin 5) 1
    have hsign : Perm.sign (e (e.symm t)) = 1 :=
      sign_eq_one_of_simple_of_two_lt_card (by rw [hcard]; decide) e.toMonoidHom (e.symm t)
    rw [e.apply_symm_apply, show Perm.sign t = -1 from Perm.sign_swap (by decide)] at hsign
    exact ((by decide : (-1 : ℤˣ) ≠ 1) hsign).elim

set_option maxRecDepth 8192 in
private theorem five_square_test : ∀ m ∈ (96 : ℕ).divisors, 1 < m →
    ¬ 5 ∣ m ∧ ¬ 25 * m ∣ Nat.factorial 9 ∧ 25 * m < 275 * (9 + 1) ∧
      ∀ d ∈ m.divisors, d ≡ 1 [MOD 25] → d = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem divisor_cases : ∀ n ∈ (2400 : ℕ).divisors,
    n ∣ 480 ∨ n.primeFactors.card ≤ 2 ∨ ∃ m ∈ (96 : ℕ).divisors, 1 < m ∧ n = 25 * m := by
  decide +kernel

/-- Every nonsolvable simple group whose order divides 2400 has order sixty. -/
theorem card_eq_sixty_of_simple_dvd_2400 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 2400) : Nat.card G = 60 := by
  rcases divisor_cases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | ⟨m, hm, hpos, hG⟩
  · exact card_eq_sixty_of_simple_dvd_480 G hns h
  · exact (hns (isSolvable_of_primeFactors_card_le_two G h)).elim
  · obtain ⟨hp, hfac, hbound, htest⟩ := five_square_test m hm hpos
    exact (not_isSimpleGroup_of_sylow_five_square (k := 9) hG hp hpos hfac hbound htest inferInstance).elim

end Erdos1160
