module

public import Erdos1160.FiveLineCentralizer
public import Erdos1160.FiveLineDistance
public import Erdos1160.SharedFiveLineScreen
public import Erdos1160.SmallDegreeExclusions
import Erdos1160.CrossSylowNormalizerAction
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Excluding simple groups of order 32400

The distance bound leaves six Sylow five-subgroups in a line
normalizer of order 900. Its action on the line is nontrivial.
Neither possible centralizer order allows two Sylow five-subgroups.
-/

@[expose] public section

open Subgroup
open Erdos1160.SeedFourteen

namespace Erdos1160.Order32400

local instance fivePrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

private theorem distance_test :
    ∀ r ∈ (1296 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 32400 ∣ r.factorial) →
      ¬ (1296 / r).Coprime ((5 ^ 2 - 1) * (5 ^ 2 - 5)) →
      ∀ d ∈ (1296 : ℕ).divisors, 1 < d → (d ≤ 32 → 32400 ∣ d.factorial) →
        ∀ b ∈ (1296 / d).divisors, 1 < b → b ≡ 1 [MOD 5] →
          32400 / d ≠ 150 → 32400 / d ≠ 450 → 32400 / d ≠ 1350 →
          let k := d * b / r
          d % 5 ≤ k → b * (k - 1) * (b * (k - 1) + 1 - k) + (b * (k - 1) + 1) ≤ d →
            d * b = r * k → r = 216 ∧ d = 36 ∧ b = 6 := by
  decide +kernel

private theorem centralizer_cases {G : Type} [Group G] [Finite G] (L : Subgroup G)
    (hL : Nat.card L = 5) (hH : Nat.card (normalizer (L : Set G)) = 900)
    (hn : Nat.card (centralizer (L : Set G)) ≠ 900) :
    Nat.card (centralizer (L : Set G)) = 450 ∨ Nat.card (centralizer (L : Set G)) = 225 := by
  let : IsCyclic L := isCyclic_of_prime_card hL
  let f := L.normalizerMonoidHom
  have hd := f.range.card_subgroup_dvd_card
  rw [IsCyclic.card_mulAut, hL, Nat.totient_prime Nat.prime_five] at hd
  have h := card_ker_mul_card_range f
  rw [show f.ker = _ from normalizerMonoidHom_ker L, Nat.card_congr
    (subgroupOfEquivOfLe (centralizer_le_normalizer (L : Set G))).toEquiv, hH] at h
  have ht : ∀ i ∈ (4 : ℕ).divisors, i = 1 ∨ i = 2 ∨ i = 4 := by decide
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with he | he | he <;>
    rw [he] at h <;> omega

theorem simple_32400_eq_zero : gWith (fun G => IsSimpleGroup G) 32400 = 0 := by
  apply SeedFifteen.simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  have size (S : Sylow 5 G) :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 1296) hG (by decide)
  obtain ⟨P, Q, hne, hL, hm, hp, hr, hf, hd, ho, hf', hlines, hb, hb', hmb, h150,
    h450, h1350, k, _, hlo, _, he⟩ := exists_shared_five_screen hG (m := 1296) rfl
      (by decide) (by decide) hns (by decide +kernel)
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  let C := centralizer (L : Set G)
  have hdist := PrimeSquareLineGraph.distance_two_bound (by rw [hG]; decide)
    (by rw [hG]; decide) (by rw [hG]; decide) (by rw [hG]; decide)
    (fun S => (size S).1) hL P inf_le_left hlines rfl he
  have ht := distance_test _ hm hp hr hf
    (actual_prime_square_normalizer_not_coprime P (size P).1 (size P).2 hns)
    _ hd ho hf' _ hb hb' hmb h150 h450 h1350
  dsimp only at ht
  rw [he, Nat.mul_div_cancel_left _ Nat.card_pos] at ht
  obtain ⟨hcount, hi, hlocal⟩ := ht hlo hdist rfl
  have hH : Nat.card H = 900 := by
    have h := H.card_mul_index
    rw [hi, hG] at h
    omega
  have hN : Nat.card (normalizer (P : Set G)) = 150 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hcount, hG] at h
    omega
  have hn : Nat.card C ≠ 900 := five_line_centralizer_ne (by rw [hG]; decide)
    P (size P).1 L inf_le_left hL hlocal hN hH.dvd
  have hle (S : Sylow 5 G) (h : L ≤ S.toSubgroup) : S.toSubgroup ≤ C := by
    let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (size S).1
    exact le_centralizer_iff.mp (h.trans S.le_centralizer)
  have hpc := hle P inf_le_left
  have hqc := hle Q inf_le_right
  rcases centralizer_cases L hL hH hn with hC | hC
  · exact false_of_two_sylow_five_small_overgroup (size P).1 hne C hpc hqc (Or.inr (Or.inl hC))
  · let A := P.subtype hpc
    have hi := (sylow_card_index_of_card_eq_prime_pow_mul A (a := 2) (k := 9) hC (by decide)).2
    have h1 : Nat.card (Sylow 5 C) = 1 := by
      have ht : ∀ d ∈ (9 : ℕ).divisors, d ≡ 1 [MOD 5] → d = 1 := by decide
      exact ht _ (Nat.mem_divisors.mpr ⟨hi ▸ A.card_dvd_index, by decide⟩)
        (card_sylow_modEq_one 5 C)
    let : Subsingleton (Sylow 5 C) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact hne (Sylow.subtype_injective (Subsingleton.elim A (Q.subtype hqc)))

end Erdos1160.Order32400

/-- info: 'Erdos1160.Order32400.simple_32400_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order32400.simple_32400_eq_zero
