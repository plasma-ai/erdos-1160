module

public import Erdos1160.SharedFiveCounts
public import Erdos1160.FiveLineFlags
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup MulAction
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.SeedFourteen

local instance order14400PairPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem order14400_pair_data {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 14400) (hns : ¬Group.IsSolvable G) (P Q : Sylow 5 G) (hne : P ≠ Q)
    (hL : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5) :
    let L := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (L : Set G)
    Nat.card (Lines L) = H.index ∧ Nat.card (Sylow 5 H) = 6 ∧
      ((H.index = 12 ∧ Nat.card (Sylow 5 G) = 36) ∨
       (H.index = 16 ∧ Nat.card (Sylow 5 G) = 96) ∨
       (H.index = 48 ∧ Nat.card (Sylow 5 G) = 96)) := by
  have hP (S : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 576) hG (by decide)
  obtain ⟨hm,hpos,hmod,hfac⟩ := cross_sylow_count P (hG ▸ (by decide : 5 ∣ 14400)) hns (hP P).2
  rw [hG] at hfac
  obtain ⟨hd, ho, hf, hcard, hb, hb', hmb, _, h450, _, k, hk, hlo, hbd, he⟩ :=
    shared_five_pair_screen hG (m := 576) rfl (by decide) (by decide) P Q hne hL
  have htab : ∀ r ∈ (576 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 14400 ∣ r.factorial) →
      ¬(576/r).Coprime ((5^2-1)*(5^2-5)) → ∀ d ∈ (576 : ℕ).divisors, 1 < d → (d ≤ 32 → 14400 ∣ d.factorial) →
      ∀ b ∈ (576 / d).divisors, 1 < b → b ≡ 1 [MOD 5] → 14400/d ≠ 450 →
      ∀ k ∈ Finset.range (d+1), d%5 ≤ k → k*(b*(k-1)+1-k) ≤ d → d*b = r*k →
        b = 6 ∧ ((d = 12 ∧ r = 36) ∨ (d = 16 ∧ r = 96) ∨ (d = 48 ∧ r = 96)) := by decide +kernel
  exact ⟨hcard, htab _ hm hpos hmod (fun _ => hfac)
    (actual_prime_square_normalizer_not_coprime P (hP P).1 (hP P).2 hns)
    _ hd ho hf _ hb hb' hmb h450 k hk hlo hbd he⟩

theorem order14400_intersection_card {G : Type} [Group G] [Finite G] (hG : Nat.card G = 14400)
    {P Q : Sylow 5 G} (hne : P ≠ Q) {z : G} (hz : z ≠ 1) (hzP : z ∈ P) (hzQ : z ∈ Q) :
    Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5 := by
  exact shared_intersection_card (fun S =>
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 576) hG (by decide)).1)
    hne hz hzP hzQ

end Erdos1160.SeedFourteen
