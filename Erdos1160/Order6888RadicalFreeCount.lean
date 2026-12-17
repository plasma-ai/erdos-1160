module

public import Erdos1160.Order6888SimpleCount
public import Erdos1160.SingleSimpleSocleClassBudget
public import Erdos1160.SeedThirteenProperTerminalCap
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.SeedThirteenSimpleAutCatalogue
import Erdos1160.Order3444Solvable
import all Erdos1160.FullIndexPrimeSylowCount

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def socleOrders6888 : Finset ℕ := {168, 6888}

private def autCap6888 (s : ℕ) : ℕ :=
  if s = 168 then 336 else s ^ s.primeFactorsList.length

private def simpleCap6888 (s : ℕ) : ℕ :=
  if s = 168 then 1400 else 24961276182528000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem simple_order_mem_socleOrders6888 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hn : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 6888) : Nat.card H ∈ socleOrders6888 := by
  let : IsSimpleGroup H := hi
  have htest : ∀ s ∈ socleFactoredDivisors 6888,
      s ∈ socleOrders6888 ∨ s ∣ 3444 ∨ impossibleProper s := by decide +kernel
  rcases htest _ (socleFactoredDivisors_eq 6888 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h
  · exact h
  · exact (hn (isSolvable_of_card_dvd_order3444 H h)).elim
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hn)).elim

/-- Count radical-free groups of order 6888 by their simple socle. -/
theorem radical_free_order6888_le :
    gWith (fun G => solvableRadical G = ⊥) 6888 ≤ 24961276182530800 := by
  have hb := radical_free_le_single_simple_socle_cost (by decide : 1 < 6888)
    socleOrders6888 autCap6888 simpleCap6888 simple_order_mem_socleOrders6888
    (by decide +kernel)
    (by
      intro H hi _ hs
      let : IsSimpleGroup H := hi
      by_cases h : Nat.card H = 168
      · have hm : Nat.card H ∈ simpleSocleOrders := by rw [h]; decide
        have haut := simpleAutMultiple_dvd_bound H hm
        rw [h] at haut
        simpa only [autCap6888, h, ite_true] using Nat.le_of_dvd (by decide : 0 < 336) haut
      · rw [autCap6888, ite_eq_right h]
        exact (card_mulAut_le_card_pow_rank H).trans
          (Nat.pow_le_pow_right Nat.card_pos (rank_le_prime_factor_length H)))
    (by
      intro s hs
      have he : s = 168 ∨ s = 6888 := by simpa only [socleOrders6888, mem_insert, mem_singleton] using hs
      rcases he with rfl | rfl
      · exact (simple_nonabelian_le_radical_free 168).trans properTerminal_168
      · exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order6888_simple_le)
  exact hb.trans_eq (by decide +kernel)

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.radical_free_order6888_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.radical_free_order6888_le
