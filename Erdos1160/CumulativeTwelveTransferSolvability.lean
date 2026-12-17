module

public import Erdos1160.SmallSylowTransferSolvability
import Erdos1160.External.Burnside.Burnside
import Erdos1160.SmallNonmaximalPrimePowers

/-!
# Solvability at seven orders with small Sylow normalizer actions

Burnside transfer or a normal Sylow subgroup proves solvability in each
case.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem solvable_of_two_powers (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p ^ a * q ^ b) : Group.IsSolvable G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact burnside_solvable hG

private theorem solvable_of_odd_cubefree {m : ℕ} (hm : 0 < m) (ho : Odd m)
    (hc : ∀ p ∈ m.primeFactors, ¬ p ^ 3 ∣ m)
    (G : FiniteGrp.{0}) (hG : Nat.card G = m) : Group.IsSolvable G := by
  apply isSolvable_of_small_nonmaximal_prime_powers G (hG.symm ▸ ho)
  rw [hG]
  intro p q hp _ _ _ hcube
  exact hc p (Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p (by decide : 3 ≠ 0)).trans hcube, hm.ne'⟩) hcube

private theorem order252_solvable (G : FiniteGrp.{0}) (hG : Nat.card G = 252) :
    Group.IsSolvable G := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact isSolvable_of_small_sylow_transfer (p := 7) (e := 1) (m := 36)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (solvable_of_two_powers 2 3 2 2 (by decide) (by decide)) G hG

/-- Seven orders in the exponent-twelve residual that satisfy the small Sylow transfer criterion. -/
def cumulativeTwelveTransferOrders : Finset ℕ := [2600, 2625, 2660, 2772, 2835, 3220, 3564].toFinset

/-- Every group whose order belongs to the seven transfer orders is solvable. -/
theorem isSolvable_of_mem_cumulativeTwelveTransferOrders {n : ℕ} (hn : n ∈ cumulativeTwelveTransferOrders)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G := by
  simp only [cumulativeTwelveTransferOrders, List.mem_toFinset, List.mem_cons,
    List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let : Fact (Nat.Prime 13) := ⟨by decide⟩
    exact isSolvable_of_small_sylow_transfer (p := 13) (e := 1) (m := 200)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (solvable_of_two_powers 2 5 3 2 (by decide) (by decide)) G hG
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact isSolvable_of_small_sylow_transfer (p := 3) (e := 1) (m := 875)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (solvable_of_two_powers 5 7 3 1 (by decide) (by decide)) G hG
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact isSolvable_of_small_sylow_transfer (p := 2) (e := 2) (m := 665)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (solvable_of_odd_cubefree (by decide) (by decide) (by decide +kernel)) G hG
  · let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact isSolvable_of_small_sylow_transfer (p := 11) (e := 1) (m := 252)
      (by decide) (by decide) (by decide) (by decide +kernel)
      order252_solvable G hG
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact isSolvable_of_small_sylow_transfer (p := 5) (e := 1) (m := 567)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (solvable_of_two_powers 3 7 4 1 (by decide) (by decide)) G hG
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact isSolvable_of_small_sylow_transfer (p := 2) (e := 2) (m := 805)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (solvable_of_odd_cubefree (by decide) (by decide) (by decide +kernel)) G hG
  · let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact isSolvable_of_small_sylow_transfer (p := 11) (e := 1) (m := 324)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (solvable_of_two_powers 2 3 2 4 (by decide) (by decide)) G hG

end Erdos1160

/--
info: 'Erdos1160.isSolvable_of_mem_cumulativeTwelveTransferOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_mem_cumulativeTwelveTransferOrders
