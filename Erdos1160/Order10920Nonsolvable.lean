module

public import Erdos1160.Order10920InvolutionFusion
public import Erdos1160.Order10920PrimaryCount
public import Erdos1160.SeedFourteenLinkedPrimeLifts
import all Erdos1160.SeedFourteenSmallSylowActionCaps
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1680Simple
import all Erdos1160.Order1040InvolutionBudget

public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

private theorem false_of_simple_order10920 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 10920) (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨h13,h7,hcases⟩ := Order10920.counts G hG hns
  obtain ⟨t,ht,hdiv,hct⟩ := Order10920.marked_involution G hG hns h13
  have hi {p a : ℕ} [Fact p.Prime] (P : Sylow p G) (he : 10920 = p * a) (ha : ¬p ∣ a) :=
    actual_incidence_conditions 5 (by decide : 2 < 10920) hG he ha hns P
  have h3i (P : Sylow 3 G) := hi P (by decide : 10920 = 3 * 3640) (by decide)
  have h5i (P : Sylow 5 G) := hi P (by decide : 10920 = 5 * 2184) (by decide)
  have h13i (P : Sylow 13 G) := hi P (by decide : 10920 = 13 * 840) (by decide)
  rcases hcases with h | ⟨h5,h3 | h3⟩
  · exact Order10920.no_ninety_one G hG (by decide) (by decide) (by decide) (fun Q => (h5i Q).1)
      (fun Q => (h5i Q).2.1.trans (h ▸ rfl)) h ht hdiv hct
  · exact Order10920.no_ninety_one G hG (by decide) (by decide) (by decide) (fun Q => (h3i Q).1)
      (fun Q => (h3i Q).2.1.trans (h3 ▸ rfl)) h3 ht hdiv hct
  have hc3 (P : Sylow 3 G) : Nat.card (centralizer (P : Set G)) = 6 :=
    Order10920.centralizer_test P (h3i P).1 hns ((h3i P).2.1.trans (h3 ▸ rfl) : _ = 12)
      (by decide) (by decide) (· = 6) (by decide +kernel)
  have hc13 (P : Sylow 13 G) : Nat.card (centralizer (P : Set G)) = 26 ∨ Nat.card (centralizer (P : Set G)) = 52 :=
    Order10920.centralizer_test P (h13i P).1 hns ((h13i P).2.1.trans (h13 ▸ rfl) : _ = 104)
      (by decide) (by decide) (fun c => c = 26 ∨ c = 52) (by decide +kernel)
  let P : Sylow 5 G := default
  rcases Order10920.centralizer_test P (h5i P).1 hns ((h5i P).2.1.trans (h5 ▸ rfl) : _ = 20)
      (by decide) (by decide) (fun c => c = 5 ∨ c = 10) (by decide +kernel) with hc | hc
  · let Q : Sylow 3 G := default
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (Q : Set G)) 2
      (hc3 Q ▸ (by decide))
    have hz2 : orderOf (z : G) = 2 := (Subgroup.orderOf_coe z).trans hz
    have hf := Order10920.involution_fusion_of_centralizer_five G hG h5 P (h5i P).1 hc ht hz2
    have hle : Q.toSubgroup ≤ centralizer ({(z : G)} : Set G) := fun x hx =>
      mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp z.property x hx)
    have hd : 3 ∣ Nat.card (centralizer ({(z : G)} : Set G)) :=
      (dvd_of_eq (h3i Q).1.symm).trans (card_dvd_of_le hle)
    rw [← card_centralizer_eq_of_isConj hf] at hd
    exact (by decide : ¬3 ∣ 104) (hd.trans hct)
  · exact Order10920.false_of_ten G hG h3 h5 h7 h13 hc3
      (fun Q => (order1680_sylow_centralizer_card_eq Q P).trans hc) hc13

theorem nonsolvable_order10920_le :
    gWith (fun G => ¬ Group.IsSolvable G) 10920 ≤ 88043733432 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 10920 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hi⟩
    let : IsSimpleGroup G := hi
    exact false_of_simple_order10920 G hG (nonsolvable_of_simple_composite_even G (hG ▸ (by decide)) (hG ▸ (by decide)))
  have hz : gWith (fun G => IsSimpleGroup G) 10920 = 0 := by simp [gWith,he]
  simpa only [hz,zero_add] using nonsolvable_order10920_le_simple_add

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order10920_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order10920_le
