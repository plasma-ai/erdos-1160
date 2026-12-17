module

public import Erdos1160.Order9216CoreCount
public import Erdos1160.Order6912Structure
import all Erdos1160.SmallTernaryHallCoreCounts
import Erdos1160.JointFiniteSeedAfterAbelianRankFiveKernels
import all Erdos1160.Order1728NormalSylow
import Erdos1160.OrderTwentySeven
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SplitActionCount

@[expose] public section

namespace Erdos1160

/-- Bound the normal Sylow two family by the ternary action on its binary kernel. -/
theorem order27648_normal_two_le : gWith HasNormalSylowTwo 27648 ≤ (2 ^ 60 * (5 * 729 ^ 3)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R (E : FiniteGrp.{0}) := ∃ N : Subgroup E, N.Normal ∧ Nat.card N = 1024
  have hcover : classesWith HasNormalSylowTwo 27648 ⊆ classesWith R 27648 := by
    rintro _ ⟨G, ⟨hG, P, hn⟩, rfl⟩
    exact ⟨G, ⟨hG, P, hn,
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 10) (k := 27) hG (by decide)).1⟩, rfl⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = 1024) (hQ : Nat.card Q = 27) :
      gWith (HasSplitPresentation N Q) 27648 ≤ 729 ^ 3 := by
    let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hR := rank_le_of_card_two_pow N (a := 10) hN
    have hweights : ∀ d : Fin 11, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 729 := by
      decide +kernel
    have hS := (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
      (IsPGroup.of_card (n := 10) hN) S)).trans (hweights ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)
    have hQr : Group.rank Q ≤ 3 := by
      have he := rank_le_prime_factor_length Q
      rw [hQ] at he
      exact he.trans (by decide +kernel)
    exact gWith_split_le_of_sylow_aut N Q 27648 729 3 (IsPGroup.of_card (n := 3) hQ) hQr S hS (by decide)
  calc
    _ ≤ gWith R 27648 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 1024 * (g 27 * 729 ^ 3) := normal_hall_splits_count (by decide) (by decide) hbound
    _ ≤ (2 ^ 60 * (5 * 729 ^ 3)) := by
      rw [g_twenty_seven]
      exact Nat.mul_le_mul_right _ order1024_classes_le_two_pow60

theorem order27648_normal_ternary_le :
    gWith HasNormalTernarySubgroup 27648 ≤
      327090644018971570560842105618432000 * 27648 + 2 ^ 67 * 27648 + 2 ^ 60 * 1024 :=
  small_normal_odd_le 10 _ _ _ 27648 27648 1024 order9216_count_le
    order3072_le_two_pow67 order1024_classes_le_two_pow60
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1160
