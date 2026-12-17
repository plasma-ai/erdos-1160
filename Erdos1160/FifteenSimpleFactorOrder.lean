module

public import Erdos1160.FifteenOrderDivisors
import Erdos1160.FifteenRadicalFree
import all Erdos1160.Order1260SimpleDivisors

/-! # Simple factors at odd part fifteen -/

@[expose] public section

open Equiv Subgroup
namespace Erdos1160

theorem card_eq_sixty_of_simple_dvd_two_pow_mul_fifteen (G : FiniteGrp.{0}) [IsSimpleGroup G]
    {a : ℕ} (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 2 ^ a * 15) : Nat.card G = 60 := by
  have hrad (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
    let : N.Normal := hn
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right fun ht => ?_
    let : Group.IsSolvable (⊤ : Subgroup G) := ht ▸ hs
    exact hns (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
      (Subgroup.topEquiv (G := G)).surjective)
  obtain ⟨a, _, ha⟩ := exists_card_two_pow_mul_fifteen_of_dvd_of_not_solvable (a := a) hd hns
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

theorem false_of_order1920_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 1920) : False := by
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
    have htwo : 2 ∣ Nat.card G := by rw [hG]; decide
    have hp := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp htwo
    omega
  have h := card_eq_sixty_of_simple_dvd_two_pow_mul_fifteen G (a := 7) hns
    (by rw [hG]; decide)
  omega

end Erdos1160
