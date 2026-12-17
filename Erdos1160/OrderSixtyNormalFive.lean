module

public import Erdos1160.NormalPrime
public import Erdos1160.OrderTwelve
import Erdos1160.SylowCore

/-!
# Groups of order sixty with a normal subgroup of order five

Every action of a group of order twelve on the cyclic group of order five
kills its Sylow three subgroups. Such an action therefore factors through
a quotient with at most four elements.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Actions on a cyclic group of prime order kill any subgroup whose order is
coprime to the order of its automorphism group. -/
theorem card_actions_on_prime_le_index_of_coprime (p : ℕ) [Fact p.Prime]
    {P : Type} [Group P] [Finite P] (A : Subgroup P)
    (hcop : (Nat.card A).Coprime (p - 1)) :
    Nat.card (P →* MulAut (CyclicPrime p)) ≤ A.index := by
  let : Finite (MulAut (CyclicPrime p)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime p) => (e : CyclicPrime p → CyclicPrime p)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] : Finite (D →* MulAut (CyclicPrime p)) := Finite.of_injective
    (fun φ : D →* MulAut (CyclicPrime p) => (φ : D → MulAut (CyclicPrime p))) DFunLike.coe_injective
  have hp : p.Prime := Fact.out
  have hcyc : Nat.card (CyclicPrime p) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card (MulAut (CyclicPrime p)) = p - 1 := by
    rw [IsCyclic.card_mulAut, hcyc, Nat.totient_prime hp]
  let N := Subgroup.normalClosure (A : Set P)
  have hAN : A ≤ N := Subgroup.subset_normalClosure
  have hkill (φ : P →* MulAut (CyclicPrime p)) : N ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    let a : A := ⟨x, hx⟩
    have hdA : orderOf (φ x) ∣ Nat.card A :=
      (orderOf_map_dvd (φ.comp A.subtype) a).trans (orderOf_dvd_natCard a)
    have hdAut : orderOf (φ x) ∣ p - 1 := hAut ▸ orderOf_dvd_natCard (φ x)
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hdA hdAut))
  let lift (φ : P →* MulAut (CyclicPrime p)) := QuotientGroup.lift N φ (hkill φ)
  have hinj : Function.Injective lift := by
    intro f h he
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun he ((QuotientGroup.mk' N) x)
  calc
    _ ≤ Nat.card ((P ⧸ N) →* MulAut (CyclicPrime p)) := Nat.card_le_card_of_injective lift hinj
    _ ≤ Nat.card (P ⧸ N) := card_actions_on_prime_le p (P ⧸ N)
    _ ≤ A.index := by
      rw [← N.index_eq_card]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero A.index_ne_zero_of_finite)
        (Subgroup.index_dvd_of_le hAN)

private theorem card_actions_of_order_twelve_on_five_le (P : FiniteGrp.{0})
    (hP : Nat.card P = 12) : Nat.card (P →* MulAut (CyclicPrime 5)) ≤ 4 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A : Sylow 3 P := Classical.choice inferInstance
  have hA : Nat.card A = 3 ∧ A.index = 4 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul A (a := 1) (k := 4) hP (by decide)
  have hc : (Nat.card A).Coprime (5 - 1) := by rw [hA.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 5 (A : Subgroup P) hc).trans_eq hA.2

/-- At most twenty-eight groups of order sixty have a normal subgroup of order five. -/
theorem normal_five_sixty_classes_le : gWith (HasNormalPrime 5) 60 ≤ 28 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  calc
    _ ≤ 4 * g 12 := normal_prime_classes_le_of_actions_le 5 12 4 (by decide)
      card_actions_of_order_twelve_on_five_le
    _ ≤ 28 := Nat.mul_le_mul_left 4 g_twelve_le_seven

/-- info: 'Erdos1160.normal_five_sixty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_five_sixty_classes_le

end Erdos1160
