module

public import Erdos1160.Order16320Simple
public import Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenProperCatalogue
import Erdos1160.Order8160Simple

/-! # Nonsolvable groups of order 16320 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

/-- The only possible nonabelian simple factor orders are 60 and 4080. -/
theorem gWith_order16320_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 16320 ≤ 90849904518572339778480 := by
  let S : Finset ℕ := {60, 4080}
  let D : Finset ℕ := {60, 120, 240, 480, 960, 1020, 2040, 4080, 8160, 16320}
  have hc (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 16320) : Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors 16320, m ∈ S ∨ m = 8160 ∨ m = 16320 ∨
        extraExcluded m := by decide +kernel
    rcases ht _ (socleFactoredDivisors_eq 16320 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
    · exact h
    · exact (not_isSimpleGroup_of_order8160 H h hi).elim
    · exact (not_isSimpleGroup_of_order16320 H h hi).elim
    · exact (extraExcluded_false H hs h).elim
  have hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ 16320 := by decide +kernel
  have hS : S ⊆ catalogueOrders := by decide +kernel
  have hD : ∀ d ∈ D, d ∣ 16320 ∧ 1 < d ∧ 16320 ≤ 2 ^ 9 * d := by decide +kernel
  have hcharge (d : ℕ) (hd : d ∈ D) :
      gWith (fun G => solvableRadical G = ⊥) d ≤ catalogueRadicalCap S d := by
    obtain ⟨hdv, hgt, _⟩ := hD d hd
    have h := radical_free_le_single_simple_socle_cost hgt (S.filter (· ∣ d)) catalogueAut catalogueCap
      (fun H hi hns hdiv => mem_filter.mpr ⟨hc H hi hns (hdiv.trans hdv), hdiv⟩)
      (fun a ha b hb hab => hpair a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (hab.trans hdv))
      (fun H hi hna h => catalogueAut_le H hi hna (hS (mem_filter.mp h).1))
      (fun _ h => catalogueCap_le (hS (mem_filter.mp h).1))
    unfold catalogueRadicalCap
    split
    · exact le_min (properTerminalCap_sound ‹_›) h
    · exact h
  have hcover (G : FiniteGrp.{0}) (hg : Nat.card G = 16320) (hns : ¬ Group.IsSolvable G) :
      Nat.card (G ⧸ solvableRadical G) ∈ D := by
    apply single_socle_terminal_of_aut_divisor hc _ hpair G hg hns
    intro H _ h d hd hdiv _
    have ht : ∀ d ∈ socleFactoredDivisors 16320, (∃ s ∈ S, s ∣ d) → d ∈ D := by decide +kernel
    exact ht _ (socleFactoredDivisors_eq 16320 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) ⟨_, h, hdiv⟩
  have h := nonsolvable_le_sum_of_radical_quotient_cost (fuel := 9) (by decide : 0 < 16320) D
    (catalogueRadicalCap S) hcover hcharge (fun d hd => (hD d hd).2.2)
  exact h.trans (by decide +kernel)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order16320_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order16320_nonsolvable_le
