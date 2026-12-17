module

public import Erdos1160.SeedThirteenProperLiftRows1
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.Order3444Solvable
import Erdos1160.Order1260SimpleDivisors
import Erdos1160.PrimeSylowElements

@[expose] public section

open Finset Subgroup

namespace Erdos1160.SeedThirteen

/-- The Sylow seven and eleven counts exclude both possible Sylow five counts. -/
theorem false_of_simple_order4620 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 4620)
    (hn : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h5 (P : Sylow 5 G) := actual_incidence_conditions 4 (by decide : 2 < 4620) hG
    (by decide : 4620 = 5 * 924) (by decide) hn P
  have h7 (P : Sylow 7 G) := actual_incidence_conditions 4 (by decide : 2 < 4620) hG
    (by decide : 4620 = 7 * 660) (by decide) hn P
  have h11 (P : Sylow 11 G) := actual_incidence_conditions 4 (by decide : 2 < 4620) hG
    (by decide : 4620 = 11 * 420) (by decide) hn P
  have b5 : ∀ r ∈ socleFactoredDivisors 924, primeSylowIncidenceConditions 4 4620 5 r →
      r = 66 ∨ r = 231 := by decide +kernel
  have b7 : ∀ r ∈ socleFactoredDivisors 660, primeSylowIncidenceConditions 4 4620 7 r → r = 330 := by decide +kernel
  have b11 : ∀ r ∈ socleFactoredDivisors 420, primeSylowIncidenceConditions 4 4620 11 r → r = 210 := by decide +kernel
  rw [socleFactoredDivisors_eq] at b5 b7 b11
  let P : Sylow 5 G := default
  have c7 := b7 _ (h7 default).2.2.1 (h7 default).2.2.2
  have c11 := b11 _ (h11 default).2.2.1 (h11 default).2.2.2
  rcases b5 _ (h5 P).2.2.1 (h5 P).2.2.2 with h | h
  · have hrec := not_dvd_card_normalizer_of_reciprocal (q := 7) P (h5 P).1 (by decide)
      (fun Q => (h7 Q).1) (fun Q => by rw [(h7 Q).2.1, c7]; decide)
    apply hrec
    rw [(h5 P).2.1, h]
    decide
  · let A (p : ℕ) : Set G := {x | orderOf x = p}
    have hA5 : 924 ≤ (A 5).ncard := by
      change 924 ≤ Nat.card {g : G // orderOf g = 5}
      simpa only [h, Nat.reduceSub, Nat.reduceMul] using
        sylow_card_mul_pred_le_card_orderOf (fun Q => (h5 Q).1)
    have hA7 : 1980 ≤ (A 7).ncard := by
      change 1980 ≤ Nat.card {g : G // orderOf g = 7}
      simpa only [c7, Nat.reduceSub, Nat.reduceMul] using
        sylow_card_mul_pred_le_card_orderOf (fun Q => (h7 Q).1)
    have hA11 : 2100 ≤ (A 11).ncard := by
      change 2100 ≤ Nat.card {g : G // orderOf g = 11}
      simpa only [c11, Nat.reduceSub, Nat.reduceMul] using
        sylow_card_mul_pred_le_card_orderOf (fun Q => (h11 Q).1)
    have dis {a b : ℕ} (hab : a ≠ b) : Disjoint (A a) (A b) :=
      Set.disjoint_left.mpr fun _ (ha : _ = a) (hb : _ = b) => hab (ha.symm.trans hb)
    have dis' : Disjoint (A 5 ∪ A 7) (A 11) := disjoint_sup_left.mpr ⟨dis (by decide), dis (by decide)⟩
    have hsum := Set.ncard_le_card ((A 5 ∪ A 7) ∪ A 11)
    rw [Set.ncard_union_eq dis', Set.ncard_union_eq (dis (by decide : 5 ≠ 7)), hG] at hsum
    omega

/-- Neither admissible simple socle has enough automorphisms for a radical-free group of order 4620. -/
theorem radical_free_order4620_eq_zero : gWith (fun G => solvableRadical G = ⊥) 4620 = 0 := by
  let S : Finset ℕ := {60, 660}
  have hc : ∀ d ∈ socleFactoredDivisors 4620, d ≠ 4620 → d ∈ S ∨ d = 420 ∨ impossibleProper d := by
    decide +kernel
  have hs (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 4620) : Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 4620
    · exact (false_of_simple_order4620 H he hns).elim
    rcases hc _ (socleFactoredDivisors_eq 4620 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with h | h | h
    · exact h
    · have hh := card_eq_sixty_of_simple_dvd_1260 (G := H) hns (h ▸ (by decide : 420 ∣ 1260))
      rw [hh]
      decide
    · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim
  have he : {G : FiniteGrp.{0} | Nat.card G = 4620 ∧ solvableRadical G = ⊥} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hR⟩
    have ha : S ⊆ simpleSocleOrders := by decide
    obtain ⟨s, hm, _, hd⟩ := exists_single_simple_radical_quotient_bounds hs
      (fun H hi h => @simpleAutMultiple_dvd_bound H hi (ha h))
      (by decide +kernel : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ 4620) G hG
      (nonsolvable_of_radical_free (by rw [hG]; decide) hR)
    rw [hR, ← Subgroup.index_eq_card, Subgroup.index_bot, hG] at hd
    have hb : ∀ s ∈ S, ¬ 4620 ∣ simpleAutMultiple s := by decide
    exact hb s hm hd
  simp [gWith, he]

theorem gWith_order4620_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 4620 ≤ 848400 := by
  simpa only [radical_free_order4620_eq_zero, Nat.zero_add] using proper_lifts_4620

end Erdos1160.SeedThirteen
