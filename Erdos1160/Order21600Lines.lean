module

public import Erdos1160.FiveLineDegreeTwelve
public import Erdos1160.SharedFiveLineScreen

/-!
# Shared Sylow five intersections at order 21600

In degree twelve an element of order three cannot centralize a
subgroup of order 25. The remaining shared line normalizers have
order 300 or 600, and each has six Sylow five-subgroups.
-/

@[expose] public section

open Subgroup Equiv
open Erdos1160.SeedFourteen

namespace Erdos1160.Order21600

local instance lineFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem line_test :
    ∀ r ∈ (864 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 21600 ∣ r.factorial) →
      ∀ d ∈ (864 : ℕ).divisors, 1 < d → (d ≤ 32 → 21600 ∣ d.factorial) →
      ∀ b ∈ (864 / d).divisors, 1 < b → b ≡ 1 [MOD 5] →
        21600 / d ≠ 150 → 21600 / d ≠ 450 → 21600 / d ≠ 1350 →
          let k := d * b / r
          d % 5 ≤ k → k * (b * (k - 1) + 1 - k) ≤ d → d * b = r * k →
            b = 6 ∧ (d = 12 ∨ (r = 216 ∧ (d = 36 ∨ d = 72))) := by
  decide +kernel

theorem pair_data (hG : Nat.card G = 21600) (hns : ¬ Group.IsSolvable G)
    (P Q : Sylow 5 G) (hne : P ≠ Q)
    (hL : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5) :
    let L := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (L : Set G)
    Nat.card (Sylow 5 H) = 6 ∧ Nat.card (Sylow 5 G) = 216 ∧ Nat.card H ∣ 600 := by
  have hP (S : Sylow 5 G) :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 864) hG (by decide)
  obtain ⟨hm, hpos, hmod, hfac⟩ := cross_sylow_count P (hG ▸ (by decide : 5 ∣ 21600)) hns (hP P).2
  rw [hG] at hfac
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  obtain ⟨hd, ho, hf', _, hb, hb', hmb, h150, h450, h1350, k, _, hlo, hbd, hf⟩ :=
    shared_five_pair_screen hG (m := 864) rfl (by decide) (by decide) P Q hne hL
  have hcardH : Nat.card H = 21600 / H.index := by
    rw [← hG, ← H.card_mul_index,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  have ht := line_test _ hm hpos hmod (fun _ => hfac) _ hd ho hf'
    _ hb hb' hmb h150 h450 h1350
  dsimp only at ht
  rw [hf, Nat.mul_div_cancel_left _ Nat.card_pos] at ht
  obtain ⟨hb, he⟩ := ht hlo hbd rfl
  rcases he with he | ⟨hr, he⟩
  · exact (no_five_line_degree_twelve P L (hP P).1 hL inf_le_left he hb (by rw [hG]; decide)).elim
  refine ⟨hb, hr, ?_⟩
  change Nat.card H ∣ 600
  rcases he with he | he <;> rw [hcardH, he]
  decide

theorem five_card (hG : Nat.card G = 21600) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 5 G) = 216 := by
  obtain ⟨P, Q, hne, hL, _⟩ := exists_shared_five_screen hG (m := 864) rfl
    (by decide) (by decide) hns (by decide +kernel)
  exact (pair_data hG hns P Q hne hL).2.1

end Erdos1160.Order21600
