module

public import Erdos1160.Order20160BinaryOverlap

import Erdos1160.SylowSmallOrbit

/-!
# The last simple group count for exponent fifteen

If two different Sylow two-subgroups intersect in at most four
elements, every nontrivial Sylow orbit has size divisible by sixteen.
Neither remaining count is one modulo sixteen.
-/

@[expose] public section

open Subgroup MulAction Finset

namespace Erdos1160.Order20160

local instance conclusionTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The stabilizer of Q inside P is the restriction of the intersection P ∩ Q. -/
private theorem stabilizer_card {G : Type} [Group G] (P Q : Sylow 2 G) :
    Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = Nat.card (stabilizer P Q) := by
  let R := P.toSubgroup ⊓ Q.toSubgroup
  have h : (stabilizer P Q).map P.toSubgroup.subtype = R := by
    dsimp [R]
    rw [← P.isPGroup'.inf_normalizer_sylow Q]
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, Sylow.smul_eq_iff_mem_normalizer.mp ha⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨x, ha⟩, Sylow.smul_eq_iff_mem_normalizer.mpr hb, rfl⟩
  change Nat.card R = _
  rw [← h]
  exact card_map_of_injective P.toSubgroup.subtype_injective

theorem no_remaining (G : FiniteGrp.{0}) (hG : Nat.card G = 20160) (h : Remaining G) : False := by
  classical
  let P : Sylow 2 G := default
  let X := Sylow 2 G
  let C := orbitRel.Quotient P X
  let := Fintype.ofFinite C
  let c : C := Quotient.mk'' P
  let f (d : C) := Nat.card d.orbit
  have size (Q : Sylow 2 G) : f (Quotient.mk'' Q) = Nat.card (orbit P Q) := rfl
  have fixed (Q : Sylow 2 G) : Q ∈ fixedPoints P X ↔ Q = P := by
    exact P.isPGroup'.sylow_mem_fixedPoints_iff.trans
      ⟨fun h => Sylow.ext (P.is_maximal' Q.isPGroup' h), fun h => h ▸ le_rfl⟩
  have one (Q : Sylow 2 G) : Nat.card (orbit P Q) = 1 ↔ Q = P := by
    let := Fintype.ofFinite (orbit P Q)
    rw [Nat.card_eq_fintype_card, ← mem_fixedPoints_iff_card_orbit_eq_one]
    exact fixed Q
  have hc : f c = 1 := (one P).mpr rfl
  have total := Nat.card_congr (selfEquivSigmaOrbits' P X)
  rw [Nat.card_sigma] at total
  change Nat.card (Sylow 2 G) = ∑ d : C, f d at total
  have rest := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ c)
  rw [hc, ← total] at rest
  have dvd : 16 ∣ ∑ d ∈ Finset.univ.erase c, f d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨ne, _⟩ := Finset.mem_erase.mp hd
    revert ne
    refine Quotient.inductionOn' d (fun Q hne => ?_)
    have hn : P ≠ Q := fun he => hne (congrArg Quotient.mk'' he.symm)
    have hle := intersection_bound hG h P Q hn
    have ho := Nat.card_congr (orbitProdStabilizerEquivGroup P Q)
    rw [Nat.card_prod, ← stabilizer_card, two_size hG P] at ho
    rw [size]
    have ht : ∀ n ∈ (64 : ℕ).divisors, n ≤ 4 → 16 ∣ 64 / n := by decide +kernel
    have hd := ht _ (Nat.mem_divisors.mpr ⟨⟨_, ho.symm.trans (mul_comm _ _)⟩, by decide⟩) hle
    rwa [← ho, Nat.mul_div_cancel _ Nat.card_pos] at hd
  rcases h.2.2.1 with hr | hr <;> omega

theorem simple_count : gWith (fun G => IsSimpleGroup G) 20160 ≤ 2 ^ 150 + 2 ^ 136 := by
  have he : gWith Remaining 20160 = 0 := by
    have hs : {G : FiniteGrp.{0} | Nat.card G = 20160 ∧ Remaining G} = ∅ :=
      Set.eq_empty_of_forall_notMem fun G hm => no_remaining G hm.1 hm.2
    simp [gWith, hs]
  simpa only [he, add_zero] using simple_count_le_remaining

end Erdos1160.Order20160

namespace Erdos1160.FiniteRange

theorem cumulative_fifteen_strict :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_of_remaining_total
  simpa [fifteenSimpleOrders] using Order20160.simple_count.trans
    (by decide : (2 : ℕ) ^ 150 + 2 ^ 136 ≤ 2 ^ 152)

theorem pointwise_fifteen_strict {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 15) :
    g n < g (2 ^ 15) := by
  have hmem : n ∈ Ico 1 (2 ^ 15) := mem_Ico.2 ⟨hn, hlt⟩
  have hsingle := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
  exact hsingle.trans_lt cumulative_fifteen_strict

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.Order20160.no_remaining' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.no_remaining

/-- info: 'Erdos1160.Order20160.simple_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.simple_count

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_strict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_strict

/-- info: 'Erdos1160.FiniteRange.pointwise_fifteen_strict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.pointwise_fifteen_strict
