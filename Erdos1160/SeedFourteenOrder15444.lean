module

public import Erdos1160.Order15444Centralizer
import all Erdos1160.SeedThirteenPrimeDegreeRows
import Erdos1160.CrossSylowAction

public section

open Equiv Subgroup
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem false_of_order15444_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 15444) : False := by
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have hd := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 15444)
    omega
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1188) hG (by decide)
  obtain ⟨H, hH, h13⟩ := Order15444.exists_subgroup G hG hns
  let X := G ⧸ H
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
  have hn := card_normalizer_dvd_of_prime_degree (by decide : Nat.Prime 13)
    (Nat.card_eq_fintype_card.symm.trans (H.index_eq_card.symm.trans h13)) f hf P.toSubgroup hP
  obtain ⟨hr, hgt, hc, _⟩ := cross_sylow_count P (by rw [hG]; decide) hns hi
  have hmul := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hG] at hmul
  have he : 15444 / Nat.card (Sylow 13 G) = Nat.card (normalizer (P : Set G)) := by
    rw [← hmul, Nat.mul_div_cancel _ Nat.card_pos]
  have ht : ∀ r ∈ (1188 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 13] → ¬ 15444 / r ∣ 13 * (13 - 1) := by
    decide +kernel
  exact ht _ hr hgt hc (he ▸ hn)

/-- Every group of order 15444 is solvable. -/
theorem nonsolvable_zero_15444 : gWith (fun G => ¬ Group.IsSolvable G) 15444 = 0 := by
  have hz : {G : FiniteGrp.{0} | Nat.card G = 15444 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hi⟩
    let : IsSimpleGroup G := hi
    exact false_of_order15444_simple G hG
  have h := nonsolvable_le_simple_15444
  simpa [gWith, hz] using h

end Erdos1160.SeedFourteen
