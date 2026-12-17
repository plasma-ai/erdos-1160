module

public import Erdos1160.FiveLineCross
public import Erdos1160.FivePlaneFusion
public import Erdos1160.FiveSecondLine
public import Erdos1160.OddPlaneObstruction
public import Erdos1160.SharedFiveLineScreen
public import Erdos1160.SharedFiveSmallNormalizer
public import Erdos1160.SmallDegreeExclusions
import Erdos1160.CrossSylowNormalizerAction
import Erdos1160.TISylowOrbit

/-!
# Excluding simple groups of order 28800

If two Sylow five-subgroups share a line, an orbit count forces
a second shared line in the same Sylow subgroup. Paths through these
two line orbits give too many conjugates. In the disjoint case the
normalizer has order 50 and the character obstruction applies.
-/

@[expose] public section

open Subgroup
open Erdos1160.SeedFourteen Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.Order28800

local instance fivePrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

private theorem distance_test :
    ∀ r ∈ (1152 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 28800 ∣ r.factorial) →
      ¬ (1152 / r).Coprime ((5 ^ 2 - 1) * (5 ^ 2 - 5)) →
      ∀ d ∈ (1152 : ℕ).divisors, 1 < d → (d ≤ 32 → 28800 ∣ d.factorial) →
        ∀ b ∈ (1152 / d).divisors, 1 < b → b ≡ 1 [MOD 5] →
          28800 / d ≠ 150 → 28800 / d ≠ 450 → 28800 / d ≠ 1350 →
          let k := d * b / r
          d % 5 ≤ k → b * (k - 1) * (b * (k - 1) + 1 - k) + (b * (k - 1) + 1) ≤ d →
            d * b = r * k → (6 ≤ b ∧ d < b * 5 ∧ ¬ r ≡ b [MOD 25]) ∨
              (r = 576 ∧ d = 96) := by
  decide +kernel

variable {G : Type} [Group G] [Finite G]

private theorem normalizer_card (hG : Nat.card G = 28800) (P : Sylow 5 G)
    (hr : Nat.card (Sylow 5 G) = 576) : Nat.card (normalizer (P : Set G)) = 50 := by
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hr, hG] at h
  omega

private theorem pair_data [IsSimpleGroup G] (hG : Nat.card G = 28800)
    (hns : ¬ Group.IsSolvable G) (P Q : Sylow 5 G) (hne : P ≠ Q)
    (hL : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5) :
    let L := P.toSubgroup ⊓ Q.toSubgroup
    let b := Nat.card (Sylow 5 (normalizer (L : Set G)))
    6 ≤ b ∧ Nat.card (Lines L) < b * 5 ∧ ¬ Nat.card (Sylow 5 G) ≡ b [MOD 25] := by
  have size (S : Sylow 5 G) :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 1152) hG (by decide)
  obtain ⟨hm, hp, hr, hf⟩ := cross_sylow_count P (by rw [hG]; decide) hns (size P).2
  rw [hG] at hf
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  obtain ⟨hd, ho, hf', hlines, hb, hb', hmb, h150, h450, h1350, k, _, hlo, _, he⟩ :=
    shared_five_pair_screen hG (m := 1152) rfl (by decide) (by decide) P Q hne hL
  have hdist := PrimeSquareLineGraph.distance_two_bound (by rw [hG]; decide)
    (by rw [hG]; decide) (by rw [hG]; decide) (by rw [hG]; decide)
    (fun S => (size S).1) hL P inf_le_left hlines rfl he
  have ht := distance_test _ hm hp hr (fun _ => hf)
    (actual_prime_square_normalizer_not_coprime P (size P).1 (size P).2 hns)
    _ hd ho hf' _ hb hb' hmb h150 h450 h1350
  dsimp only at ht
  rw [he, Nat.mul_div_cancel_left _ Nat.card_pos] at ht
  rcases ht hlo hdist rfl with h | ⟨hc, hi⟩
  · dsimp only
    rw [hlines]
    exact h
  have hproper : P.toSubgroup ≠ ⊤ := by
    intro ht
    have h := (size P).2
    rw [ht, index_top] at h
    contradiction
  have hH : Nat.card H = 300 := by
    have h := H.card_mul_index
    rw [hi, hG] at h
    omega
  exact (false_of_shared_five_line_inverting_normalizer P Q (size P).1 (size Q).1 hproper hne
    (normalizer_card hG P hc) hL hH.dvd).elim

theorem simple_28800_eq_zero : gWith (fun G => IsSimpleGroup G) 28800 = 0 := by
  apply SeedFifteen.simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  have size (S : Sylow 5 G) :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 1152) hG (by decide)
  have hP (S : Sylow 5 G) := (size S).1
  by_cases hti : ∀ {P Q : Sylow 5 G} {x : G}, x ≠ 1 → x ∈ P.toSubgroup → x ∈ Q.toSubgroup → P = Q
  · let P : Sylow 5 G := default
    have hm := card_sylow_modEq_one_of_trivial_intersections P hti
    rw [hP] at hm
    obtain ⟨hd, hp, _, _⟩ := cross_sylow_count P (by rw [hG]; decide) hns (size P).2
    have ht : ∀ r ∈ (1152 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 25] → r = 576 := by
      decide +kernel
    have hN := normalizer_card hG P (ht _ hd hp hm)
    have hproper : P.toSubgroup ≠ ⊤ := by
      intro ht
      have h := (size P).2
      rw [ht, index_top] at h
      contradiction
    let : Fintype P := Fintype.ofFinite _
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP P)
    exact OddPlane.impossible hG hns (hP P) P.toSubgroup.subtype
      (OddPlane.fusion_of_disjoint P (hP P) hproper hN (fun _ _ hx hp hq => hti hx hp hq))
  push Not at hti
  obtain ⟨P, Q, x, hx, hp, hq, hne⟩ := hti
  have hL := shared_intersection_card hP hne hx hp hq
  obtain ⟨_, hlt, hm⟩ := pair_data hG hns P Q hne hL
  obtain ⟨R, hpr, hK, hne'⟩ := PrimeSquareLineGraph.second_line hP P _ inf_le_left hm
  have hb := (pair_data hG hns P R hpr hK).1
  have hcross := PrimeSquareLineGraph.cross_bound (by rw [hG]; decide) (by rw [hG]; decide)
    (by rw [hG]; decide) (by rw [hG]; decide) hP hL hK hne' P inf_le_left inf_le_left
  exact hlt.not_ge ((Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hb)).trans hcross)

end Erdos1160.Order28800

/-- info: 'Erdos1160.Order28800.simple_28800_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order28800.simple_28800_eq_zero
