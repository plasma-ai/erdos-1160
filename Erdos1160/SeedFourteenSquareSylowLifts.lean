module

public import Erdos1160.Order8400SquareSylow
public import Erdos1160.Order11760SquareSylow
public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order4200MarkedSylow
import Erdos1160.MarkedSylowSimpleCounts
import Erdos1160.Order2800Solvable
import Erdos1160.Order2100SimpleDivisors
import Erdos1160.SimplePrimeGenerationRank
import Erdos1160.DihedralBinaryKernelCount

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def squareAut (s : ℕ) :=
  if s = 4200 ∨ s = 5880 then s ^ 4 else catalogueAut s

private noncomputable def squareCap (s : ℕ) :=
  if s = 4200 then 795745067024793600 else if s = 5880 then 178175756705300640000 else catalogueCap s

private theorem squareAut_le (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hna : ¬ IsMulCommutative H)
    (hs : Nat.card H = 4200 ∨ Nat.card H = 5880 ∨ Nat.card H ∈ catalogueOrders) :
    Nat.card (MulAut H) ≤ squareAut (Nat.card H) := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 4200 ∨ Nat.card H = 5880
  · have hd : 7 ∣ Nat.card H := by rcases he with h | h <;> rw [h] <;> decide
    have hr := prime_pow_rank_le_card_of_simple (G := H) Nat.prime_seven hd
    have hrank : Group.rank H ≤ 4 := by
      by_contra! h
      have h5 := (Nat.pow_le_pow_right (by decide : 0 < 7) (show 5 ≤ Group.rank H from h)).trans hr
      rcases he with h | h <;> rw [h] at h5 <;> omega
    simpa only [squareAut,ite_eq_left he] using (card_mulAut_le_card_pow_rank H).trans
      (Nat.pow_le_pow_right Nat.card_pos hrank)
  · have hm := (or_assoc.mpr hs).resolve_left he
    simpa only [squareAut,ite_eq_right he] using catalogueAut_le H hi hna hm

private theorem squareCap_le {s : ℕ} (hs : s = 4200 ∨ s = 5880 ∨ s ∈ catalogueOrders) :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) s ≤ squareCap s := by
  by_cases h1 : s = 4200
  · subst s
    exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order4200_simple_le
  by_cases h2 : s = 5880
  · subst s
    exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order5880_simple_le
  simpa only [squareCap,ite_eq_right h1,ite_eq_right h2] using catalogueCap_le ((hs.resolve_left h1).resolve_left h2)

private theorem square_socle_lifts {n fuel : ℕ} (hn : 0 < n) (hle : n ≤ 16384)
    (hpair : ¬ 3600 ∣ n ∧ ¬ 10080 ∣ n) (S : Finset ℕ)
    (hs : ∀ s ∈ S, s = 4200 ∨ s = 5880 ∨ s ∈ catalogueOrders)
    (h60 : 60 ∈ S)
    (hc : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ m = 2100 ∨ m = 2800 ∨ extraExcluded m)
    (hf : ∀ s ∈ S, n ≤ 2 ^ fuel * s) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n +
      singleSocleLiftCharge S n fuel squareAut squareCap := by
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith HasSimpleRadicalSocle n := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG hle hns with h | h | ⟨_, hd, h1, _, _⟩
    · exact h
    · exact (hpair.2 (hG ▸ mixed_order_dvd h)).elim
    · exact (hpair.1 (h1.trans hd)).elim
  apply hSingle.trans
  apply single_radical_socle_lift_bound hn S squareAut squareCap _ (fun H hi hna hm => squareAut_le H hi hna (hs _ hm))
    (fun s hm => squareCap_le (hs _ hm)) hf
  intro H hi hns hd
  let : IsSimpleGroup H := hi
  rcases hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (order2100_simple_divisor_eq_sixty H (h ▸ dvd_rfl) hns ▸ h60)
  · exact (hns (isSolvable_of_card_dvd_2800 H (h ▸ dvd_rfl))).elim
  · exact (extraExcluded_false H hns h).elim

theorem nonsolvable_order8400_le :
    gWith (fun G => ¬ Group.IsSolvable G) 8400 ≤ 1298982368914469409983609909854328 := by
  let S : Finset ℕ := {60, 168, 336, 1680, 4200}
  have h := square_socle_lifts (fuel := 8) (by decide : 0 < 8400) (by decide) (by decide)
    S (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  rw [show singleSocleLiftCharge S 8400 8 squareAut squareCap = 58955160576668101578659854328 by decide +kernel] at h
  exact h.trans (Nat.add_le_add_right gWith_order8400_simple_le _)

theorem nonsolvable_order11760_le :
    gWith (fun G => ¬ Group.IsSolvable G) 11760 ≤ 206154102906139130586899692511912 := by
  let S : Finset ℕ := {60, 168, 336, 1680, 5880}
  have h := square_socle_lifts (fuel := 8) (by decide : 0 < 11760) (by decide) (by decide)
    S (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  rw [show singleSocleLiftCharge S 11760 8 squareAut squareCap = 36222680921277925161278230636088 by decide +kernel] at h
  exact h.trans (Nat.add_le_add_right gWith_order11760_simple_le _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order8400_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order8400_le

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order11760_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order11760_le
