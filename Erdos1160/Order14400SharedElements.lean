module

public import Erdos1160.Order14400SharedPairs

/-! # Shared elements at order 14400 -/

@[expose] public section

open Subgroup MulAction Finset

namespace Erdos1160.SeedFourteen

local instance order14400ElementsPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {G : Type} [Group G] [Finite G]

private theorem five_order (hG : Nat.card G = 14400) (P : Sylow 5 G) : Nat.card P = 25 :=
  (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 576) hG (by decide)).1

theorem shared_five_generator (hG : Nat.card G = 14400) (P : Sylow 5 G)
    (z : P) (hz : z ≠ 1) (Q : Sylow 5 G) (hQP : Q ≠ P) (hQ : (z : G) ∈ Q) :
    let L := P.toSubgroup ⊓ Q.toSubgroup
    zpowers (z : G) = L ∧ Nat.card L = 5 := by
  exact shared_five_generator_of_card (five_order hG) P z hz Q hQP hQ

theorem four_dvd_card_shared_five_elements (hG : Nat.card G = 14400) (P : Sylow 5 G) :
    4 ∣ Nat.card (SharedFiveElements P) := by
  exact four_dvd_card_shared_of_card (five_order hG) P

theorem card_shared_five_elements_eq_sixteen [IsSimpleGroup G] (hG : Nat.card G = 14400)
    (hns : ¬Group.IsSolvable G) (P : Sylow 5 G) (hr : Nat.card (Sylow 5 G) = 96) :
    Nat.card (SharedFiveElements P) = 16 := by
  have h := shared_five_count_constraints (five_order hG) P
    (fun Q hne hL => (order14400_pair_data hG hns P Q hne hL).2.1)
  dsimp only at h
  rw [hr] at h
  omega

end Erdos1160.SeedFourteen
