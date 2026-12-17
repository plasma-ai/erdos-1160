module

public import Erdos1160.Order14400FixedLine
public import Erdos1160.TwelveLineBipartition
public import Erdos1160.Order14400SixteenLines

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SeedFourteen

local instance order14400SimplePrime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem gWith_order14400_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 14400 = 0 := by
  have hEmpty : {G : FiniteGrp.{0} | Nat.card G = 14400 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have hh := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 14400))
      rw [hG] at hh
      omega
    have hP (S : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 576) hG (by decide)
    let U : Sylow 5 G := default
    obtain ⟨hm,hpos,hmod,hf⟩ := cross_sylow_count U (hG ▸ (by decide : 5 ∣ 14400)) hns (hP U).2
    have hscreen := actual_prime_square_normalizer_not_coprime U (hP U).1 (hP U).2 hns
    have htab : ∀ r ∈ (576 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 14400 ∣ r.factorial) →
        ¬(576/r).Coprime ((5^2-1)*(5^2-5)) → ¬5^2 ∣ r-1 := by decide +kernel
    obtain ⟨P,Q,hne,hL⟩ := exists_shared_sylow_subgroup_of_count (v := 5) (fun S => (hP S).1)
      (by decide : 0 < 5^2) (htab _ hm hpos hmod (fun _ => hG ▸ hf) hscreen) (by decide +kernel)
    obtain ⟨hd,hb,hcase⟩ := order14400_pair_data hG hns P Q hne hL
    rcases hcase with ⟨hi,hr⟩ | ⟨hi,hr⟩ | ⟨_,hr⟩
    · exact PrimeSquareLineGraph.false_of_twelve_two_line_degree (fun S => (hP S).1) hL P inf_le_left
        (hd.trans hi) hb hr (by rw [hG]; decide)
    · exact false_of_order14400_sixteen_lines hG P Q hne hL (hd.trans hi) hb hr
    · obtain ⟨R,hPR,hR,hi⟩ := order14400_sixteen_of_ninety_six hG hns P hr
      obtain ⟨hd',hb',_⟩ := order14400_pair_data hG hns P R hPR hR
      exact false_of_order14400_sixteen_lines hG P R hPR hR (hd'.trans hi) hb' hr
  simp [gWith,hEmpty]

end Erdos1160.SeedFourteen
