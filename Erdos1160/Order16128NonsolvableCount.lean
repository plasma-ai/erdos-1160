module

public import Erdos1160.Order16128Simple
public import Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenProperCatalogue
import Erdos1160.Order8064SimpleCount
import Erdos1160.PrimeOrderGeneratorCensus
import Erdos1160.OddTwentyOneCayleyCoreBound

/-! # Nonsolvable groups of order 16128 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def order16128Aut (s : ℕ) : ℕ :=
  if s = 8064 then (288 * 6) ^ 4 else catalogueAut s

private noncomputable def order16128Cap (s : ℕ) : ℕ :=
  if s = 8064 then 3800997510231307918694400 else catalogueCap s

private noncomputable def order16128RadicalCap (S : Finset ℕ) (d : ℕ) : ℕ :=
  let c := ∑ s ∈ S.filter (· ∣ d), order16128Cap s * (order16128Aut s / s) ^ (d / s).primeFactorsList.length
  if d ∈ properTerminalOrders then min (properTerminalCap d) c else c

private theorem simple_odd_twenty_one_exponent (G : FiniteGrp.{0}) [IsSimpleGroup G]
    {u : ℕ} (hg : Nat.card G = 2 ^ u * 21) (hn : ¬ Group.IsSolvable G) : u = 3 ∨ u = 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply binary_exponent_eq_three_or_four_of_nonsolvable_odd_twenty_one_core_free hg hn
  intro N hN hP
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right
  intro he
  obtain ⟨a,ha⟩ := hP.exists_card_eq
  have hd : 3 ∣ Nat.card N := by rw [he, Subgroup.card_top, hg]; exact dvd_mul_of_dvd_right (by decide) _
  rw [ha] at hd
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

theorem gWith_order16128_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 16128 ≤ 74011418314382900625639178402570551 := by
  let S : Finset ℕ := {168,336,504,1008,1344,2016,2688,4032,8064}
  let D : Finset ℕ := {168,336,504,672,1008,1344,2016,2688,4032,5376,8064,16128}
  have hc (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 16128) : Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors 16128, m ∈ S ∨ m = 5376 ∨ m = 16128 ∨
        extraExcluded m := by decide +kernel
    rcases ht _ (socleFactoredDivisors_eq 16128 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
    · exact h
    · have hy := simple_odd_twenty_one_exponent (u := 8) H h hs
      omega
    · exact (not_isSimpleGroup_of_order16128 H h hi).elim
    · exact (extraExcluded_false H hs h).elim
  have hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ 16128 := by decide +kernel
  have hS : ∀ s ∈ S, s = 8064 ∨ s ∈ catalogueOrders := by decide +kernel
  have haut (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hna : ¬ IsMulCommutative H)
      (hs : Nat.card H ∈ S) : Nat.card (MulAut H) ≤ order16128Aut (Nat.card H) := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 8064
    · have hns : ¬ Group.IsSolvable H := fun h => hna (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h))
      simp only [order16128Aut, he]
      apply card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1152) (r := 4) (M := 288)
        (by decide) (by decide) (by decide) (by decide) _ _ H he hns
      · rw [← socleFactoredDivisors_eq]
        decide +kernel
      · rw [← socleFactoredDivisors_eq]
        decide +kernel
    · simpa [order16128Aut, he] using catalogueAut_le H hi hna ((hS _ hs).resolve_left he)
  have hcap (s : ℕ) (hs : s ∈ S) :
      gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ order16128Cap s := by
    by_cases he : s = 8064
    · subst s
      exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order8064_simple_le
    · simpa [order16128Cap, he] using catalogueCap_le ((hS _ hs).resolve_left he)
  have hD : ∀ d ∈ D, d ∣ 16128 ∧ 1 < d ∧ 16128 ≤ 2 ^ 7 * d := by decide +kernel
  have hcharge (d : ℕ) (hd : d ∈ D) :
      gWith (fun G => solvableRadical G = ⊥) d ≤ order16128RadicalCap S d := by
    obtain ⟨hdv, hgt, _⟩ := hD d hd
    have h := radical_free_le_single_simple_socle_cost hgt (S.filter (· ∣ d)) order16128Aut order16128Cap
      (fun H hi hns hdiv => mem_filter.mpr ⟨hc H hi hns (hdiv.trans hdv), hdiv⟩)
      (fun a ha b hb hab => hpair a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (hab.trans hdv))
      (fun H hi hna h => haut H hi hna (mem_filter.mp h).1)
      (fun _ h => hcap _ (mem_filter.mp h).1)
    unfold order16128RadicalCap
    split
    · exact le_min (properTerminalCap_sound ‹_›) h
    · exact h
  have hcover (G : FiniteGrp.{0}) (hg : Nat.card G = 16128) (hns : ¬ Group.IsSolvable G) :
      Nat.card (G ⧸ solvableRadical G) ∈ D := by
    apply single_socle_terminal_of_aut_divisor hc _ hpair G hg hns
    intro H _ h d hd hdiv _
    have ht : ∀ d ∈ socleFactoredDivisors 16128, (∃ s ∈ S, s ∣ d) → d ∈ D := by decide +kernel
    exact ht _ (socleFactoredDivisors_eq 16128 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) ⟨_, h, hdiv⟩
  have h := nonsolvable_le_sum_of_radical_quotient_cost (fuel := 7) (by decide : 0 < 16128) D
    (order16128RadicalCap S) hcover hcharge (fun d hd => (hD d hd).2.2)
  exact h.trans (by decide +kernel)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order16128_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order16128_nonsolvable_le
