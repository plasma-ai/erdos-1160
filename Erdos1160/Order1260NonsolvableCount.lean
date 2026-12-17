module

public import Erdos1160.NormalPrime

import Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order1260SolvableNormal
import Erdos1160.OrderFourHundredTwenty
import Erdos1160.OrderOneHundredEighty
import all Erdos1160.OrderThreeHundredSixtySolvableNormal
import all Erdos1160.SolvableOrderFourHundredEighty
import Mathlib.GroupTheory.Nilpotent

/-!
# The nonsolvable classes of order 1260

The nonsolvable quotient by an elementary abelian normal subgroup has order
divisible by sixty, so the kernel has order three or seven. A normal Sylow
seven subgroup of the order-420 quotient lifts through the order-three kernel.
-/

@[expose] public section

namespace Erdos1160

private theorem prime_power_cases_of_dvd_twenty_one {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hd : p ^ r ∣ 21) : p ^ r = 3 ∨ p ^ r = 7 := by
  have hpdiv : p ∣ 3 * 7 := (dvd_pow_self p hr.ne').trans hd
  rcases hp.dvd_mul.mp hpdiv with h3 | h7
  · have he := ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one
    subst p
    have hle : ¬ 2 ≤ r := fun h => (by decide : ¬ 3 ^ 2 ∣ 21) ((pow_dvd_pow 3 h).trans hd)
    exact Or.inl (by rw [show r = 1 by omega, pow_one])
  · have he := ((Nat.dvd_prime Nat.prime_seven).mp h7).resolve_left hp.ne_one
    subst p
    have hle : ¬ 2 ≤ r := fun h => (by decide : ¬ 7 ^ 2 ∣ 21) ((pow_dvd_pow 7 h).trans hd)
    exact Or.inr (by rw [show r = 1 by omega, pow_one])

/-- A nonsolvable group of order 1260 has a normal subgroup of order seven. -/
theorem order1260_normal_seven_of_nonsolvable (G : FiniteGrp.{0}) (hG : Nat.card G = 1260)
    (hns : ¬ Group.IsSolvable G) : HasNormalPrime 7 G := by
  obtain ⟨K, hKn, hKb, hKs⟩ := exists_nontrivial_solvable_normal_of_order1260 G hG
  let : K.Normal := hKn
  let : Group.IsSolvable K := hKs
  obtain ⟨N, p, r, hNn, hp, hr, hN, _⟩ :=
    exists_normal_prime_exponent_of_nontrivial_solvable_normal K hKb
  let : N.Normal := hNn
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent N := (IsPGroup.of_card hN : IsPGroup p N).isNilpotent
  have hnsQ : ¬ Group.IsSolvable (G ⧸ N) := fun hQ =>
    hns ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨inferInstance, hQ⟩)
  have hdQ : Nat.card (G ⧸ N) ∣ 1260 := hG ▸ N.card_quotient_dvd_card
  have hprod : Nat.card N * Nat.card (G ⧸ N) = 1260 :=
    (N.index_eq_card ▸ N.card_mul_index).trans hG
  obtain ⟨m, hm⟩ := sixty_dvd_card_of_nonsolvable_dvd_1260 hdQ hnsQ
  have hdN : Nat.card N ∣ 21 := by
    refine ⟨m, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 60) ?_⟩
    calc
      60 * 21 = Nat.card N * Nat.card (G ⧸ N) := hprod.symm
      _ = 60 * (Nat.card N * m) := by rw [hm]; ac_rfl
  rcases prime_power_cases_of_dvd_twenty_one hp hr (hN ▸ hdN) with h3 | h7
  · have hN3 := hN.trans h3
    have hQ420 : Nat.card (G ⧸ N) = 420 := by rw [hN3] at hprod; omega
    obtain ⟨T, hTn, hT⟩ := exists_normal_seven_of_card_four_hundred_twenty hQ420
    have hcount (d : ℕ) (hd : d ∣ 3) (hm : d ≡ 1 [MOD 7]) : d = 1 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
      change d % 7 = 1 at hm
      omega
    exact normal_prime_of_quotient_prime N Nat.prime_seven hN3 (by decide) hcount T hTn hT
  · exact ⟨N, hNn, hN.trans h7⟩

/-- At most 36180 nonsolvable isomorphism classes have order 1260. -/
theorem gWith_nonsolvable_order1260_le :
    gWith (fun G => ¬ Group.IsSolvable G) 1260 ≤ 36180 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hcover : classesWith (fun G => ¬ Group.IsSolvable G) 1260 ⊆
      classesWith (HasNormalPrime 7) 1260 := by
    rintro _ ⟨G, ⟨hG, hns⟩, rfl⟩
    exact ⟨G, ⟨hG, order1260_normal_seven_of_nonsolvable G hG hns⟩, rfl⟩
  calc
    _ ≤ gWith (HasNormalPrime 7) 1260 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ 180 * g 180 := normal_prime_classes_le 7 180 (by decide)
    _ ≤ 36180 := Nat.mul_le_mul_left 180 g_one_hundred_eighty_le

end Erdos1160

/--
info: 'Erdos1160.order1260_normal_seven_of_nonsolvable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1260_normal_seven_of_nonsolvable

/--
info: 'Erdos1160.gWith_nonsolvable_order1260_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_order1260_le
