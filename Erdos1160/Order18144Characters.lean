module

public import Erdos1160.InverterCases
public import Erdos1160.PairedInvolutions
public import Erdos1160.SmallDegreeExclusions

/-!
# An involution in the center of a Sylow two-subgroup at order 18144

The centralizer must have order divisible by 32. Inverse fusion at seven
forces an equation between that order, a character degree and a trace.
The strict trace bound rules out the endpoints.
-/

@[expose] public section

open Subgroup Erdos1160.CharacterRows Erdos1160.SeedThirteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem edge_impossible :
    ∀ d ∈ socleFactoredDivisors 18144, 2 ≤ d → d + 1 ∣ 18144 →
      ∀ c ∈ socleFactoredDivisors 18144, 32 ∣ c →
        ∀ b ∈ Finset.Ioo (-(d : ℤ)) (d : ℤ), (d : ℤ) ≡ b [ZMOD 4] →
          (18144 : ℤ) * (d - b) ^ 2 ≠ 7 * c ^ 2 * d * (d + 1) := by
  decide +kernel

theorem simple_18144_eq_zero : gWith (fun G => IsSimpleGroup G) 18144 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let T : Sylow 2 G := default
  have hT : Nat.card T = 32 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 5) (k := 567) hG (by decide)).1
  obtain ⟨t, ht, hle⟩ := exists_central_involution T (by rw [hT]; decide)
  let C := centralizer ({t} : Set G)
  have hc : 32 ∣ Nat.card C := hT ▸ card_dvd_of_le hle
  let P : Sylow 7 G := default
  obtain ⟨hP, _, hN⟩ := seven_18144.normalizer (by decide) (by decide) rfl (by decide) hG hns P
  obtain ⟨_, _, _, h⟩ := paired_involutions (by decide : 2 < 7) hns P hP hN
  obtain ⟨_, d, b, hmin, hd, hd', hmod, hlo, hhi, heq⟩ := h t ht
  have hdiv : Nat.card C ∣ 18144 := by rw [← hG]; exact C.card_subgroup_dvd_card
  rw [hG] at hd hd' heq
  have h := edge_impossible
  rw [socleFactoredDivisors_eq] at h
  exact h d (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hmin hd' _
    (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hc b (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩) hmod heq

end Erdos1160.SeedFifteen
