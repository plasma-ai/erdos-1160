module

public import Erdos1160.Order3960NonsolvableReduction
import Erdos1160.Order3960EvenAction
import Erdos1160.Order3960AbelianSylowTransfer

/-!
# The nonsolvable count at order 3960
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The parity obstruction gives a Sylow two subgroup of exponent two.
Transfer then excludes a nonsolvable simple group of order 3960. -/
theorem order3960_not_simple_of_nonsolvable (G : FiniteGrp.{0}) (hG : Nat.card G = 3960)
    (hn : ¬ Group.IsSolvable G) : ¬ IsSimpleGroup G := by
  classical
  intro hs
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 88 := (order3960_simple_sylow_eleven G hG hn P).2.2
  let Q : Sylow 2 N := default
  have hQ : Nat.card Q = 8 := by rw [Q.card_eq_multiplicity, hN]; decide +kernel
  let S : Sylow 2 G := Sylow.ofCard (Q.toSubgroup.map N.subtype) (by
    rw [card_map_of_injective N.subtype_injective, hQ, hG]; decide +kernel)
  have hS : Nat.card S = 8 := by rw [S.card_eq_multiplicity, hG]; decide +kernel
  have hSN : S.toSubgroup ≤ N := map_subtype_le _
  have hsq (x : S) : x ^ 2 = 1 := by
    have hno (y : S) : orderOf y ≠ 4 := fun h =>
      order3960_no_four_in_eleven_normalizer G hG hn P y (hSN y.property) ((Subgroup.orderOf_coe y).trans h)
    have hd : orderOf x ∣ 8 := hS ▸ orderOf_dvd_natCard x
    have htest : ∀ d ∈ (8 : ℕ).divisors, d ∣ 2 ∨ d = 4 ∨ d = 8 := by decide +kernel
    rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h
    · exact orderOf_dvd_iff_pow_eq_one.mp h
    · exact (hno x h).elim
    · exact (hno (x ^ 2) (by rw [orderOf_pow, h]; decide)).elim
  let : IsMulCommutative S := ⟨⟨fun x y => by
    have hinv (w : S) : w⁻¹ = w :=
      (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hsq w)).symm
    calc
      x * y = (x * y)⁻¹ := (hinv _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
      _ = y * x := by rw [hinv, hinv]⟩⟩
  exact order3960_false_of_abelian_sylow_two G hG S

/-- The five proper radical quotients contribute at most 11,586,954,240
nonsolvable isomorphism classes of order 3960. -/
theorem gWith_order3960_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 3960 ≤ 11586954240 := by
  have hempty : classesWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 3960 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G, ⟨hG, hn, hs⟩, _⟩
    exact order3960_not_simple_of_nonsolvable G hG hn hs
  have hz : gWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 3960 = 0 := by
    change (classesWith _ _).ncard = 0
    rw [hempty, Set.ncard_empty]
  simpa only [hz, zero_add] using gWith_order3960_nonsolvable_le_simple_add

end Erdos1160
