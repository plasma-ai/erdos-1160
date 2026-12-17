module

public import Erdos1160.SharedFiveLineScreen
public import Erdos1160.FiveLineNeighborOrbits

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SeedFourteen

local instance order16200SimplePrime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem gWith_order16200_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 16200 = 0 := by
  have hEmpty : {G : FiniteGrp.{0} | Nat.card G = 16200 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have hh := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 16200))
      rw [hG] at hh
      omega
    obtain ⟨P,Q,hne,hL,hr,hpos,hmod,hfac,hd,hdpos,hdfac,hdegree,hb,hbpos,hbm,h150,h450,h1350,k,hk,hlo,hbd,hf⟩ :=
      exists_shared_five_screen (m := 648) hG (by decide) (by decide) (by decide) hns (by decide +kernel)
    have htab : ∀ r ∈ (648 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 16200 ∣ r.factorial) →
        ∀ d ∈ (648 : ℕ).divisors, 1 < d → (d ≤ 32 → 16200 ∣ d.factorial) →
        ∀ b ∈ (648 / d).divisors, 1 < b → b ≡ 1 [MOD 5] →
        16200/d ≠ 150 → 16200/d ≠ 450 → 16200/d ≠ 1350 →
        ∀ k ∈ Finset.range (d+1), d%5 ≤ k → k*(b*(k-1)+1-k) ≤ d → d*b = r*k →
        d = 27 ∧ b = 6 ∧ r = 81 := by decide +kernel
    obtain ⟨hD,hB,hR⟩ := htab _ hr hpos hmod hfac _ hd hdpos hdfac _ hb hbpos hbm h150 h450 h1350 k hk hlo hbd hf
    have hP (S : Sylow 5 G) := (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 648) hG (by decide)).1
    have hx := PrimeSquareLineGraph.six_dvd_two_line_degree hP hL P inf_le_left
      (hdegree.trans hD) hB (by rw [hR]) (by decide)
    exact (by decide : ¬6 ∣ 27) hx
  simp [gWith,hEmpty]

end Erdos1160.SeedFourteen
