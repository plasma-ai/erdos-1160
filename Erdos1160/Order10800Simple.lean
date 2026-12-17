module

public import Erdos1160.Order10800SharedDegree
public import Erdos1160.FiveLineDegreeTwelve

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SeedFourteen

local instance order10800SimplePrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order10800SimplePrime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem gWith_order10800_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 10800 = 0 := by
  have hEmpty : {G : FiniteGrp.{0} | Nat.card G = 10800 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have hh := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 10800))
      rw [hG] at hh
      omega
    obtain ⟨P,Q,_,hL,hi,hr⟩ := order10800_shared_line G hG hns
    let L := P.toSubgroup ⊓ Q.toSubgroup
    have hP :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 432) hG (by decide)).1
    exact no_five_line_degree_twelve P L hP hL inf_le_left hi hr (by rw [hG]; decide)
  simp [gWith,hEmpty]

end Erdos1160.SeedFourteen
