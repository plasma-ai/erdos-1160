module

public import Erdos1160.Order3696SylowNormalizer
public import Erdos1160.NormalPrimeActionDivisors
import Erdos1160.OrderThreeHundredThirtySix

/-!
# A class bound at order 3696

Every group of this order has a normal Sylow eleven subgroup. The order-336
complement has at most sixteen actions on the cyclic kernel.
-/

public section

namespace Erdos1160

/-- Every group of order 3696 has a normal subgroup of order eleven. -/
theorem order3696_has_normal_eleven (G : FiniteGrp.{0}) (hG : Nat.card G = 3696) : HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 336) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 336 := hi ▸ P.card_dvd_index
  have test : ∀ d ∈ (336 : ℕ).divisors, d ≡ 1 [MOD 11] → d = 1 ∨ d = 12 ∨ d = 56 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 11 G) with h | h | h
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact ⟨P.toSubgroup, P.normal_of_subsingleton, hP⟩
  · exact order3696_normal_eleven_of_degree_twelve G hG h
  · exact order3696_normal_eleven_of_degree_fifty_six G hG h

/-- There are at most 1501824 group isomorphism classes of order 3696. -/
theorem g_order3696_le : g 3696 ≤ 1501824 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hc := normal_prime_classes_le_of_actions_le 11 336 16 (by decide)
    (card_actions_on_prime_le_of_divisor_bound (p := 11) (m := 336) (b := 16) (by decide +kernel))
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 3696} ⊆ classesWith (HasNormalPrime 11) 3696 := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, order3696_has_normal_eleven G hG⟩, rfl⟩
  calc
    _ ≤ gWith (HasNormalPrime 11) 3696 := Set.ncard_le_ncard hsub (classesWith_finite _ _)
    _ ≤ 16 * g 336 := hc
    _ ≤ _ := Nat.mul_le_mul_left 16 g_three_hundred_thirty_six_le_93864

/-- The nonsolvable order-3696 row satisfies the same bound. -/
theorem gWith_order3696_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 3696 ≤ 1501824 :=
  (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 3696)).trans g_order3696_le

end Erdos1160
