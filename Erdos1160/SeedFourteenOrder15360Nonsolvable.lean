module

public import Erdos1160.Order7680Nonsolvable
public import Erdos1160.Order256RankBudget
import Erdos1160.FivePointGenerators
import Erdos1160.FiveSylowFrattini
import all Erdos1160.Order1920Nonsolvable
import Erdos1160.FrattiniInvolutiveLiftCount
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp

public section

open Equiv
namespace Erdos1160.SeedFourteen

private theorem sylow_five_aut_256_le (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ 8)
    (R : Sylow 5 (MulAut N)) : Nat.card R ≤ 25 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hd := (frattini N).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP,hN] at hd
  have hr : Group.rank N ≤ 8 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (Nat.le_of_dvd (by decide) hd)
  have h := (card_sylow_five_mulAut_of_isPGroup_two_le hP R).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 3 * (Group.rank N / 4) ≤ 6 by omega))
  obtain ⟨k,hk⟩ := R.isPGroup'.exists_card_eq
  rw [hk] at h ⊢
  have ht : k < 3 := by
    by_contra! hh
    exact (by decide : ¬ 5 ^ 3 ≤ 2 ^ 6) ((Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) hh).trans h)
  exact Nat.pow_le_pow_right (by decide) (show k ≤ 2 by omega)

private theorem alternating256_le :
    gWith (ExtensionOfKernelOrder 256 (alternatingGroup (Fin 5))) 15360 ≤ 127518240068745987560885452800 := by
  let Q := alternatingGroup (Fin 5)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  have hQ : Nat.card Q = 2 ^ 2 * 15 := by
    rw [show Nat.card Q = Nat.card (alternatingGroup (Fin 5)) from rfl,nat_card_alternatingGroup,Nat.card_fin]
    decide
  have h := gWith_by_kernel_le P 256 15360
    ((4 * (8 + 1) * 2 ^ (8 ^ 2 / 2) * 25) * (2 ^ 8) ^ (2 + 1).choose 2)
    (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩)
    (fun N hN => gWith_order1920_five_point_fixed_kernel_le N Q (n := 8) hN hQ
      exists_generators_alternating_five_with_order_two_and_fifth_power
      (card_mulAut_frattini_involutive_le_of_card N (IsPGroup.of_card (p := 2) (n := 8) hN) hN)
      (sylow_five_aut_256_le N hN))
  exact h.trans (Nat.mul_le_mul_right _ order256_count_le_1966301197)

theorem nonsolvable_order15360_le :
    gWith (fun G => ¬ Group.IsSolvable G) 15360 ≤ 128384381111285316363642470400 := by
  have hQ : Nat.card (Perm (Fin 5)) = 2 ^ 3 * 15 := by rw [Nat.card_perm,Nat.card_fin]; decide
  have hs := (gWith_five_point_extension_le_of_small_binary_kernel _ (n := 7) (by decide) hQ
    exists_generators_symmetric_five_with_order_two_and_fifth_power).trans
    (Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le_73365)
  exact (gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 10).trans (Nat.add_le_add alternating256_le hs)

end Erdos1160.SeedFourteen
