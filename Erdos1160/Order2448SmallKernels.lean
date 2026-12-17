module

public import Erdos1160.NormalPrime
public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SelfCentralizingOddHall
import Erdos1160.SylowCore

/-!
# Small kernels of the degree-eighteen action at order 2448

Every proper divisor of 612 has only solvable groups. A nonsolvable group of
order 612 therefore acts trivially on an abelian kernel of order four.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Every group at a proper divisor of 612 is solvable. -/
theorem isSolvable_of_card_proper_dvd_order612 (G : FiniteGrp.{0})
    (hd : Nat.card G ∣ 612) (hlt : Nat.card G < 612) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hH hs
  let : IsSimpleGroup H := hs
  have hcert : ∀ m ∈ (612 : ℕ).divisors, m < 612 → m.primeFactors.card ≤ 2 ∨
      (17 ∈ m.primeFactors ∧ m.factorization 17 = 1 ∧
        ∀ d ∈ (m / 17 ^ m.factorization 17).divisors,
          d ≡ 1 [MOD 17] → d = 1 ∨ (m / d).Coprime 16) := by decide +kernel
  rcases hcert _ (Nat.mem_divisors.mpr ⟨hH.trans hd, by decide⟩)
      ((Nat.le_of_dvd Nat.card_pos hH).trans_lt hlt) with htwo | ⟨hp, he, hall⟩
  · exact isSolvable_of_primeFactors_card_le_two H htwo
  by_contra hn
  obtain ⟨d, hd, hm, hgt, _, hc⟩ := exists_simple_sylow_count hn rfl hp
  rcases hall d hd hm with h | h
  · omega
  · exact (hc he).1 h

private theorem trivial_action_at_order612 {Q A : Type} [Group Q] [Finite Q] [Group A] [Finite A]
    (hQ : Nat.card Q = 612) (hns : ¬ Group.IsSolvable Q) (hA : Nat.card A ∣ 6)
    (u : Q →* A) : u.ker = ⊤ := by
  by_contra hn
  let K := u.ker
  let : Group.IsSolvable K := isSolvable_of_card_proper_dvd_order612 (FiniteGrp.of K)
    (hQ ▸ K.card_subgroup_dvd_card) (by
      change Nat.card K < 612
      rw [← hQ, ← K.card_mul_index]
      exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (one_lt_index_of_ne_top hn))
  have hquot : Nat.card (Q ⧸ K) ∣ 6 :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivRange u).toEquiv).symm ▸
      u.range.card_subgroup_dvd_card.trans hA
  let : Group.IsSolvable (Q ⧸ K) := isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (Q ⧸ K))
    (Finset.card_le_card (Nat.primeFactors_mono hquot (by decide : (6 : ℕ) ≠ 0)) |>.trans
      (by decide +kernel : (6 : ℕ).primeFactors.card ≤ 2))
  exact hns (Group.isSolvable_of_subgroup_quotient K)

/-- A normal subgroup of order four at nonsolvable order 2448 contains a central involution. -/
theorem order2448_normal_two_of_normal_four (G : FiniteGrp.{0}) (hG : Nat.card G = 2448)
    (hns : ¬ Group.IsSolvable G) (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4) :
    HasNormalPrime 2 G := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hK
  let : Group.IsNilpotent K := (IsPGroup.of_card (p := 2) (n := 2) hK).isNilpotent
  let : Finite (MulAut K) := Finite.of_injective (fun f : MulAut K => (f : K → K)) DFunLike.coe_injective
  let a := MulAut.conjNormal (H := K)
  have hk : K ≤ a.ker := by
    rw [show a = MulAut.conjNormal (H := K) from rfl, conjNormal_ker_eq_centralizer]
    exact le_centralizer_iff_isMulCommutative.mpr inferInstance
  let u := QuotientGroup.lift K a hk
  have hquot : Nat.card (G ⧸ K) = 612 := by
    rw [← K.index_eq_card, K.index_eq_card_div, hG, hK]
  have hnsQ : ¬ Group.IsSolvable (G ⧸ K) := fun _ => hns (Group.isSolvable_of_subgroup_quotient K)
  have htop := trivial_action_at_order612 hquot hnsQ (card_mulAut_prime_square_dvd Nat.prime_two hK) u
  have hc : K ≤ center G := by
    apply centralizer_eq_top_iff_subset.mp
    rw [← conjNormal_ker_eq_centralizer]
    apply top_unique
    intro x _
    have hx : (QuotientGroup.mk' K x) ∈ u.ker := htop ▸ mem_top _
    exact hx
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (by rw [hK]; decide)
  exact ⟨zpowers (z : G), normal_of_le_center (zpowers_le.mpr (hc z.property)),
    (Nat.card_zpowers (z : G)).trans ((Subgroup.orderOf_coe z).trans hz)⟩

end Erdos1160
