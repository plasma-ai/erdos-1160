module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Solvable
import all Erdos1160.CumulativeElevenUpperHalfRegular
import all Erdos1160.Order2560Count
import Erdos1160.Order256RankBudget
import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.PrimeTransferSplitCount
import Mathlib.Tactic.IntervalCases

public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem solvable_le_all (n : ℕ) : gWith (fun G => Group.IsSolvable G) n ≤ g n :=
  Set.ncard_le_ncard (Set.image_mono fun _ hG => hG.1) (classes_finite n)

private theorem binary512_cofactor {n p : ℕ} (hc : SylowPrimeCertificate n p)
    (hq : n / p = 512) : g n ≤ 2 ^ 57 := by
  have h := g_le_of_sylow_prime_certificate hc
  rw [hq] at h
  exact h.trans ((Nat.mul_le_mul_left 512 order512_le_two_pow48).trans_eq (by decide))

private theorem order4352_le : g 4352 ≤ 273 * 1966301197 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hctrl : ∀ d : Fin (256 + 1), d.val ∣ 256 → d.val ≡ 1 [MOD 17] →
      d.val = 1 ∨ (17 * (256 / d.val)).Coprime (17 - 1) := by decide +kernel
  have h := g_prime_mul_le_of_sylow_transfer_aut_bound (p := 17) (m := 256) (B := 17)
    (by decide) (by decide) (by decide) hctrl (by decide) (by
      intro P hP S
      let : Finite (MulAut P) :=
        Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
      have hn : ¬ 17 ^ 2 ∣ Nat.card (MulAut P) := by
        intro h
        have hd := odd_prime_pow_dvd_glCard_of_dvd_mulAut
          (IsPGroup.of_card (show Nat.card P = 2 ^ 8 from hP)) (by decide : Nat.Prime 17) (by decide) h
        have hr := rank_le_of_card_two_pow P (show Nat.card P = 2 ^ 8 from hP)
        generalize he : Group.rank P = d at hr hd
        interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hd
      obtain ⟨j, hj⟩ := S.isPGroup'.exists_card_eq
      have hd := S.toSubgroup.card_subgroup_dvd_card
      rw [show Nat.card S.toSubgroup = 17 ^ j from hj] at hd
      have hj' : j ≤ 1 := by
        by_contra! hlo
        exact hn ((pow_dvd_pow 17 (by omega : 2 ≤ j)).trans hd)
      rw [hj, ← pow_one (17 : ℕ)]
      exact Nat.pow_le_pow_right (by decide) hj')
  exact h.trans (Nat.mul_le_mul_left 273 order256_count_le_1966301197)

theorem solvable_4352 : gWith (fun G => Group.IsSolvable G) 4352 ≤ 536800226781 := by
  exact (solvable_le_all _).trans order4352_le

theorem solvable_5632 : gWith (fun G => Group.IsSolvable G) 5632 ≤ 144115188075855872 := by
  exact (solvable_le_all _).trans (binary512_cofactor (p := 11) (by decide +kernel) (by decide))

theorem solvable_6656 : gWith (fun G => Group.IsSolvable G) 6656 ≤ 144115188075855872 := by
  exact (solvable_le_all _).trans (binary512_cofactor (p := 13) (by decide +kernel) (by decide))

end Erdos1160.SeedThirteen
