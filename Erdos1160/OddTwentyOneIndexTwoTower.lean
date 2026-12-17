module

public import Erdos1160.OddTwentyOneIndexTwoCount
public import Erdos1160.OddTwentySevenIndexTwoCover

import Erdos1160.GroupExtensionKernelCount
import Erdos1160.PrimeOddPartAffine

/-!
# The index-two tower over an order-336 core quotient
-/

@[expose] public section

namespace Erdos1160

private theorem no_normal_sylow_three_of_nonsolvable_card_three_hundred_thirty_six
    {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q = 336) (hns : ¬ Group.IsSolvable Q) :
    ∀ S : Sylow 3 Q, ¬ S.toSubgroup.Normal := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro S hS
  let : S.toSubgroup.Normal := hS
  have hQ' := hQ.trans (show (336 : ℕ) = 3 ^ 1 * (2 ^ 4 * 7) by decide)
  have hidx := (sylow_card_index_of_card_eq_prime_pow_mul S hQ' (by decide)).2
  have hquot : Nat.card (Q ⧸ S.toSubgroup) = 2 ^ 4 * 7 :=
    S.toSubgroup.index_eq_card.symm.trans hidx
  let : Group.IsSolvable (Q ⧸ S.toSubgroup) :=
    isSolvable_of_card_two_pow_mul_prime Nat.prime_seven (by decide) hquot
  let : Group.IsNilpotent S.toSubgroup := S.isPGroup'.isNilpotent
  exact hns (Group.isSolvable_of_subgroup_quotient S.toSubgroup)

/-- The preimage of the normal subgroup of order 168 gives the cyclic
index-two extension and the characteristic binary kernel for the count. -/
theorem oddTwentyOneIndexTwoFamily_of_quotient
    {E : FiniteGrp.{0}} {Q : Type*} [Group Q] [Finite Q] {r : ℕ}
    (f : E →* Q) (hf : Function.Surjective f) (hker : Nat.card f.ker = 2 ^ r)
    (hQ : Nat.card Q = 336) (hQns : ¬ Group.IsSolvable Q)
    (hcore : ∀ H : Subgroup Q, H.Normal → IsPGroup 2 H → H = ⊥)
    (Q₀ : Subgroup Q) [Q₀.Normal] (hindex : Q₀.index = 2)
    (hseven : Nat.card (Sylow 7 Q₀) = 8) : OddTwentyOneIndexTwoFamily r E := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hQ₀ : Nat.card Q₀ = 168 := by
    have h := Q₀.card_mul_index
    rw [hindex, hQ] at h
    omega
  have hn3 := no_normal_sylow_three_of_nonsolvable_card_three_hundred_thirty_six hQ hQns
  obtain ⟨L, hLnormal, hLindex, hLcard, K, hKchar, hK, _, ⟨e⟩, _, _⟩ :=
    exists_indexTwo_subgroup_core_quotient f hf hker hcore Q₀ hindex hn3
  let : L.Normal := hLnormal
  let : K.Characteristic := hKchar
  have hLquot : Nat.card (E ⧸ L) = 2 := L.index_eq_card.symm.trans hLindex
  let eL : E ⧸ L ≃* CyclicPrime 2 := mulEquivOfPrimeCardEq hLquot (by simp [CyclicPrime])
  have hSylow : Nat.card (Sylow 7 (L ⧸ K)) = 8 := by
    have hleft := Nat.card_le_card_of_surjective _
      (Sylow.mapSurjective_surjective (f := e.symm.toMonoidHom) e.symm.surjective 7)
    have hright := Nat.card_le_card_of_surjective _
      (Sylow.mapSurjective_surjective (f := e.toMonoidHom) e.surjective 7)
    exact (Nat.le_antisymm hleft hright).trans hseven
  exact ⟨FiniteGrp.of L, hQ₀ ▸ hLcard,
    ⟨K, hKchar, hK, (Nat.card_congr e.toEquiv).trans hQ₀, hSylow⟩, ⟨extensionOfQuotient L eL⟩⟩

end Erdos1160

/-- info: 'Erdos1160.oddTwentyOneIndexTwoFamily_of_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddTwentyOneIndexTwoFamily_of_quotient
