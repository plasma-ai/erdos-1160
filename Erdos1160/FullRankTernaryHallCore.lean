module

public import Erdos1160.Order6912MixedCore
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RestrictedKernelCount
import Erdos1160.OrderSixtyFourHighRank
import all Erdos1160.GroupExtensionQuotientCount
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

/-- The binary core has order 64 and full rank. Its quotient has a normal Hall subgroup of order 27. -/
def FullRankTernaryHallCore (b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Group.rank N = 6 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 27 ∧
      (∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 27) ∧ Nonempty (GroupExtension N E Q)

private theorem ternaryHallFixedKernel_le (N Q : FiniteGrp.{0}) (b : ℕ)
    (hN : Nat.card N = 2 ^ 6) (hQ : Nat.card Q = 2 ^ b * 27)
    (H : Subgroup Q) (hHn : H.Normal) (hH : Nat.card H = 27) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (64 * (2 ^ b * 27)) ≤
      81 ^ 3 * 2 ^ (b * 15) * 64 ^ (b + 1).choose 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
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
  have hS (S : Sylow 3 (MulAut N)) : Nat.card S ≤ 81 := by
    have hcap : ∀ d : Fin 8, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 81 := by
      decide +kernel
    have hd := (rank_le_of_card_two_pow N hN).trans (by decide : 6 ≤ 7)
    exact (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
      (IsPGroup.of_card hN) S)).trans (hcap ⟨Group.rank N, Nat.lt_succ_of_le hd⟩)
  have hx := primePowerSemidirect_fixed_kernel_le_of_sylow_bound N (p := 3)
    (s := 3) (by decide) φ hN hH hTcard (rank_le_of_card_two_pow T hTcard) (by decide) hS
  rw [hN, Nat.card_congr e.symm.toEquiv, hQ] at hx
  refine (Higman.gWith_le_of_order_cover (Q := fun E => Nonempty (GroupExtension N E (H ⋊[φ] T))) ?_).trans hx
  rintro E _ ⟨S⟩
  exact ⟨changeQuotient e S⟩

/-- The full-rank binary kernel contributes one isomorphism class. -/
theorem fullRankTernaryHallCore_le (b : ℕ) :
    gWith (FullRankTernaryHallCore b) (64 * (2 ^ b * 27)) ≤
      g (2 ^ b * 27) * (81 ^ 3 * 2 ^ (b * 15) * 64 ^ (b + 1).choose 2) := by
  let A (Q : FiniteGrp.{0}) := ∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 27
  let P (N E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 27 ∧
    A Q ∧ Nonempty (GroupExtension N E Q)
  let w := 81 ^ 3 * 2 ^ (b * 15) * 64 ^ (b + 1).choose 2
  have hcount (N : FiniteGrp.{0}) (hN : Nat.card N = 64) :
      gWith (P N) (64 * (2 ^ b * 27)) ≤ g (2 ^ b * 27) * w := by
    refine (gWith_by_restricted_kernel_le A (fun Q E => Nonempty (GroupExtension N E Q))
      (2 ^ b * 27) (64 * (2 ^ b * 27)) w ?_ ?_).trans (Nat.mul_le_mul_right _
        (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)))
    · rintro _ _ _ e ⟨S⟩
      exact ⟨changeQuotient e.symm S⟩
    · rintro Q hQ ⟨H, hHn, hH⟩
      exact ternaryHallFixedKernel_le N Q b hN hQ H hHn hH
  have h := gWith_by_restricted_kernel_le (fun N => Group.rank N = 6) P 64
    (64 * (2 ^ b * 27)) (g (2 ^ b * 27) * w) (by
      rintro _ _ _ e ⟨Q, hQ, hA, ⟨S⟩⟩
      exact ⟨Q, hQ, hA, ⟨changeKernel e S⟩⟩) (fun N hN _ => hcount N hN)
  exact h.trans ((Nat.mul_le_mul_right _ g_sixty_four_rank_six_le_one).trans_eq (one_mul _))

end Erdos1160
