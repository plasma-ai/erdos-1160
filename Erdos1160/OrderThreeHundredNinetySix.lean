module

public import Erdos1160.Classes
public import Erdos1160.NormalPrime
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderThirtySix
import Erdos1160.OrderThirtySixAutomorphismOrder
import Erdos1160.OrderThreeHundredNinetySixSplit
import Erdos1160.PrimeActionConjugacy
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Groups of order three hundred ninety-six

The Sylow eleven subgroup is normal. In the transfer case, the
automorphism group of the order-thirty-six complement has no factor of
eleven, so the split extension is a direct product.
-/

@[expose] public section

namespace Erdos1160

/-- Every group of order 396 has a normal subgroup of order eleven. -/
theorem order_three_hundred_ninety_six_has_normal_eleven
    (G : FiniteGrp.{0}) (hG : Nat.card G = 396) : HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rcases order_three_hundred_ninety_six_normal_or_split G hG with h | ⟨N, hN, φ, ⟨e⟩⟩
  · exact h
  · have hC : Nat.card (CyclicPrime 11) = 11 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hφ := prime_action_eq_one_of_not_dvd hC (eleven_not_dvd_card_mulAut_order_thirty_six hN) φ
    subst φ
    change G ≃* N ⋊[(1 : CyclicPrime 11 →* MulAut N)] (CyclicPrime 11) at e
    let e' := e.trans (SemidirectProduct.mulEquivProd (N := N) (G := CyclicPrime 11))
    let f := (MonoidHom.fst N (CyclicPrime 11)).comp e'.toMonoidHom
    have hf : Function.Surjective f := Prod.fst_surjective.comp e'.surjective
    have hprod := Subgroup.card_ker_mul_card_of_surjective hf
    rw [hN, hG] at hprod
    exact ⟨f.ker, inferInstance, by omega⟩

private theorem card_order_thirty_six_actions_on_eleven_le
    (P : FiniteGrp.{0}) (hP : Nat.card P = 36) :
    Nat.card (P →* MulAut (CyclicPrime 11)) ≤ 4 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q : Sylow 3 P := default
  have hQ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 4) hP (by decide)
  have hc : (Nat.card Q).Coprime (11 - 1) := by rw [hQ.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 11 (Q : Subgroup P) hc).trans_eq hQ.2

/-- There are at most two hundred isomorphism classes of groups of order 396. -/
theorem g_three_hundred_ninety_six_le : g 396 ≤ 200 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 396} =
      {G : FiniteGrp.{0} | Nat.card G = 396 ∧ HasNormalPrime 11 G} := by
    ext G
    exact ⟨fun h => ⟨h, order_three_hundred_ninety_six_has_normal_eleven G h⟩, And.left⟩
  calc
    g 396 = gWith (HasNormalPrime 11) 396 := by unfold g gWith; rw [horders]
    _ ≤ 4 * g 36 :=
      normal_prime_classes_le_of_actions_le 11 36 4 (by decide) card_order_thirty_six_actions_on_eleven_le
    _ ≤ 200 := Nat.mul_le_mul_left 4 g_thirty_six_le_fifty

/--
info: 'Erdos1160.g_three_hundred_ninety_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_ninety_six_le

end Erdos1160
