module

public import Erdos1160.Order20160LineCover
public import Erdos1160.Order20160Two

import Erdos1160.TISylowOrbit
import all Erdos1160.Order7200LineFlags

/-! # Eliminating seventy Sylow three-subgroups at order 20160 -/

@[expose] public section

open Subgroup Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.Order20160

set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

local instance threeCount : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem three_intersection_card {G : Type} [Group G] [Finite G]
    (hP : ∀ S : Sylow 3 G, Nat.card S = 9)
    {P Q : Sylow 3 G} (hne : P ≠ Q) {z : G} (hz : z ≠ 1) (hzP : z ∈ P) (hzQ : z ∈ Q) :
    Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 3 := by
  let L := P.toSubgroup ⊓ Q.toSubgroup
  have hd := card_dvd_of_le (show L ≤ P.toSubgroup from inf_le_left)
  rw [hP P] at hd
  have hneL : L ≠ P.toSubgroup := by
    intro he
    exact hne (Sylow.ext (eq_of_le_of_card_ge (he.ge.trans inf_le_right)
      ((hP Q).trans (hP P).symm).le))
  have hlt : Nat.card L < 9 :=
    (card_lt_of_lt (lt_of_le_of_ne (show L ≤ P.toSubgroup from inf_le_left) hneL)).trans_eq (hP P)
  have hbot : Nat.card L ≠ 1 := fun h =>
    hz (Subgroup.mem_bot.mp (L.eq_bot_of_card_eq h ▸ (show z ∈ L from ⟨hzP, hzQ⟩)))
  exact (by decide : ∀ d ∈ (9 : ℕ).divisors, d ≠ 1 → d < 9 → d = 3) _
    (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hbot hlt

private theorem line_test :
    ∀ d ∈ (2240 : ℕ).divisors, 55 < d →
      ∀ b ∈ (2240 / d).divisors, 1 < b → b ≡ 1 [MOD 3] →
        let k := d * b / 70
        k * (b * (k - 1) + 1 - k) ≤ d → d * b = 70 * k → d = 70 ∧ b = 4 := by
  decide +kernel

private theorem no_seventy (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) (ht : Nat.card (Sylow 3 G) = 70) :
    False := by
  have hP (S : Sylow 3 G) :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 2240) hG (by decide)
  have hpair : ∃ P Q : Sylow 3 G, P ≠ Q ∧
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 3 := by
    by_contra! hno
    let P : Sylow 3 G := default
    have hm := card_sylow_modEq_one_of_trivial_intersections P (fun {Q R z} hz hq hr => by
      by_contra hne
      exact hno Q R hne (three_intersection_card (fun S => (hP S).1) hne hz hq hr))
    rw [ht, (hP P).1] at hm
    exact (by decide : ¬ 70 ≡ 1 [MOD 3 ^ 2]) hm
  obtain ⟨P, Q, hPQ, hR⟩ := hpair
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)

  have hle (T : Sylow 3 G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP T).1
    exact (le_centralizer_iff.mp (hRT.trans T.le_centralizer)).trans (centralizer_le_normalizer _)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  let A := P.subtype hPH
  let B := Q.subtype hQH
  have hA : Nat.card A = 3 ^ 2 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  let : Nontrivial (Sylow 3 H) := ⟨⟨A, B, fun h => hPQ (Sylow.subtype_injective h)⟩⟩
  have hcard := A.card_mul_index
  rw [hA] at hcard
  have hmul : 2240 = A.index * H.index := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ 2)
    rw [← Nat.mul_assoc, hcard, H.card_mul_index, hG]
    rfl
  have hiA : A.index = 2240 / H.index := by
    rw [hmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  have hd : Nat.card (Lines R) = H.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [card_lines_mul_normalizer, Nat.mul_comm H.index, H.card_mul_index]
  obtain ⟨k, hk, hmod, hbound, hflags⟩ := PrimeSquareLineGraph.exists_line_multiplicity_bound
    (fun T => (hP T).1) hR P (show R ≤ P.toSubgroup from inf_le_left) hd
    (r := Nat.card (Sylow 3 H)) rfl
  have hNH : H ≠ ⊤ := by
    intro he
    let : R.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with he | he
    · change Nat.card R = 3 at hR
      rw [he, card_bot] at hR
      contradiction
    · change Nat.card R = 3 at hR
      rw [he, card_top, hG] at hR
      contradiction
  have hlow : 55 < H.index := by
    by_contra! hle
    have he := Nat.mul_le_mul (h H hNH) hle
    rw [H.card_mul_index, hG] at he
    omega
  have hd' : H.index ∈ (2240 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨(hP P).2 ▸ index_dvd_of_le hPH, by decide⟩
  have hb : Nat.card (Sylow 3 H) ∈ (2240 / H.index).divisors :=
    Nat.mem_divisors.mpr ⟨hiA ▸ A.card_dvd_index, hiA ▸ A.toSubgroup.index_ne_zero_of_finite⟩
  have htest := line_test _ hd' hlow _ hb Finite.one_lt_card (card_sylow_modEq_one 3 H)
  rw [ht] at hflags
  dsimp only at htest
  rw [hflags, Nat.mul_div_cancel_left _ (by decide : 0 < 70)] at htest
  obtain ⟨hd70, hb4⟩ := htest hbound rfl
  exact no_four_lines (fun S => (hP S).1) hR P inf_le_left (hd.trans hd70) hb4 ht

theorem three_count (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) :
    Nat.card (Sylow 3 G) = 280 ∨ Nat.card (Sylow 3 G) = 1120 := by
  rcases three_counts G hG h with ht | ht | ht
  · exact (no_seventy G hG h ht).elim
  · have := counts_of_three_index G hG h ht
    have := five_count G hG h
    omega
  · exact ht

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.three_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.three_count
