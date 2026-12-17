module

public import Erdos1160.Order6912Structure
public import Erdos1160.SemidirectExactSylowBound
import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderSixtyFourCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount

@[expose] public section

namespace Erdos1160

/-- Extensions of a quotient with a normal subgroup of order 27. -/
def TernaryHallCoreExtension (r b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 27 ∧
    (∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 27) ∧ ExtensionOfKernelOrder (2 ^ r) Q E

private theorem ternaryHallCoreExtension_le (r b : ℕ) (hr : r ≤ 7) :
    gWith (TernaryHallCoreExtension r b) (2 ^ r * (2 ^ b * 27)) ≤
      g (2 ^ b * 27) * (g (2 ^ r) * (81 ^ 3 * 2 ^ (b * r.choose 2) * (2 ^ r) ^ (b + 1).choose 2)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A (Q : FiniteGrp.{0}) := ∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 27
  refine (gWith_extensionOfKernelOrder_by_restricted_quotient_le A _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
      (classes_finite _)))
  rintro Q hQ ⟨H, hHn, hH⟩
  let : H.Normal := hHn
  have hidx : H.index = 2 ^ b := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
    have he := H.card_mul_index
    rwa [hH, hQ, mul_comm (2 ^ b)] at he
  obtain ⟨T, hT⟩ := Subgroup.exists_right_complement'_of_coprime
    (show (Nat.card H).Coprime H.index by rw [hH, hidx]; exact (by decide : Nat.Coprime 27 2).pow_right b)
  have hTcard : Nat.card T = 2 ^ b := hT.symm.index_eq_card.symm.trans hidx
  let φ : T →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hT).symm
  rw [gWith_extensionOfKernelOrder_mulEquiv e]
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (H ⋊[φ] T)))
  · rintro _ _ _ f ⟨S⟩
    exact ⟨changeKernel f S⟩
  · intro N hN
    have hS (S : Sylow 3 (MulAut N)) : Nat.card S ≤ 81 := by
      have hcap : ∀ d : Fin 8, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 81 := by
        decide +kernel
      have hd := (rank_le_of_card_two_pow N hN).trans hr
      exact (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
        (IsPGroup.of_card hN) S)).trans (hcap ⟨Group.rank N, Nat.lt_succ_of_le hd⟩)
    have hx := primePowerSemidirect_fixed_kernel_le_of_sylow_bound N (p := 3)
      (s := 3) (by decide) φ hN hH hTcard (rank_le_of_card_two_pow T hTcard) (by decide) hS
    rwa [hN, Nat.card_congr e.symm.toEquiv, hQ] at hx

theorem order6912_mixed_one_le : gWith (TernaryHallCoreExtension 7 1) 6912 ≤
    30 * (73365 * (81 ^ 3 * 2 ^ 21 * 128)) :=
  (ternaryHallCoreExtension_le 7 1 (by decide)).trans <|
    Nat.mul_le_mul g_fifty_four_le_thirty (Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le_73365)

theorem order6912_mixed_two_le : gWith (TernaryHallCoreExtension 6 2) 6912 ≤
    99 * (1068 * (81 ^ 3 * 2 ^ 30 * 64 ^ 3)) :=
  (ternaryHallCoreExtension_le 6 2 (by decide)).trans <|
    Nat.mul_le_mul g_one_hundred_eight_le_99 (Nat.mul_le_mul_right _ g_sixty_four_le_1068)

end Erdos1160
