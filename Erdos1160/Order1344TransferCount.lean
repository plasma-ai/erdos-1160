module

public import Erdos1160.Order1344Sylow
public import Erdos1160.NormalPrime
import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderFourHundredFortyEight
import Erdos1160.OrderOneHundredNinetyTwo

/-!
# Split and normal-prime counts at order 1344

For split extensions by a prime-order group, all actions have representatives
in a fixed Sylow subgroup of the kernel automorphism group. The coprime
Sylow bounds give the two numerical weights.
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_order1344_split_prime_le (k p B : ℕ) [Fact p.Prime]
    (hB0 : 0 < B)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = k → ∀ S : Sylow p (MulAut N), Nat.card S ≤ B) :
    gWith (HasOrder1344Split k p) 1344 ≤ g k * B := by
  let Q := FiniteGrp.of (CyclicPrime p)
  have hQ : Nat.card Q = p := by change Nat.card (CyclicPrime p) = p; simp [CyclicPrime]
  have hPred : HasOrder1344Split k p =
      fun G => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ HasSplitPresentation N Q G := by
    funext G
    apply propext
    constructor
    · rintro ⟨N, hN, Q', hQ', φ, ⟨e⟩⟩
      let f := mulEquivOfPrimeCardEq hQ' hQ
      exact ⟨N, hN, _, ⟨e.trans (SemidirectProduct.congr' (MulEquiv.refl N) f)⟩⟩
    · rintro ⟨N, hN, h⟩
      exact ⟨N, hN, Q, hQ, h⟩
  rw [hPred]
  apply gWith_split_le_of_fixed_complement_bound Q k 1344 B
  intro N hN
  let S : Sylow p (MulAut N) := default
  have hQpow : Nat.card Q = p ^ 1 := by rw [pow_one]; exact hQ
  have hr : Group.rank Q ≤ 1 := rank_le_of_card_prime_pow Q Fact.out hQpow
  simpa only [pow_one] using gWith_split_le_of_sylow_aut N Q 1344 B 1
    (IsPGroup.of_card hQpow) hr S (hB N hN S) hB0

/-- At most 4020480 classes have a normal subgroup of order seven. -/
theorem gWith_order1344_normal_seven_le : gWith (HasNormalPrime 7) 1344 ≤ 4020480 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact (normal_prime_classes_le 7 192 (by decide)).trans
    (Nat.mul_le_mul_left _ g_one_hundred_ninety_two_le)

/-- At most 1990410240 classes have a normal subgroup of order three. -/
theorem gWith_order1344_normal_three_le : gWith (HasNormalPrime 3) 1344 ≤ 1990410240 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (normal_prime_classes_le 3 448 (by decide)).trans
    (Nat.mul_le_mul_left _ g_four_hundred_forty_eight_le)

/-- Transfer to a normal subgroup of order 192 gives at most 1026060 classes. -/
theorem gWith_order1344_split_seven_le : gWith (HasOrder1344Split 192 7) 1344 ≤ 1026060 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h := gWith_order1344_split_prime_le 192 7 49 (by decide) (by
    intro N hN S
    have hb := card_sylow_mulAut_le_prod_linear_of_not_dvd_card (by rw [hN]; decide) S
    rw [hN] at hb
    exact hb.trans (by decide +kernel))
  exact h.trans (Nat.mul_le_mul_right _ g_one_hundred_ninety_two_le)

/-- A normal subgroup of order 448 gives at most 1079619840 split classes. -/
theorem gWith_order1344_split_three_le : gWith (HasOrder1344Split 448 3) 1344 ≤ 1079619840 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := gWith_order1344_split_prime_le 448 3 243 (by decide) (by
    intro N hN S
    have hb := card_sylow_mulAut_le_prod_linear_of_not_dvd_card (by rw [hN]; decide) S
    rw [hN] at hb
    exact hb.trans (by decide +kernel))
  exact h.trans (Nat.mul_le_mul_right _ g_four_hundred_forty_eight_le)

end Erdos1160
