module

public import Erdos1160.OrderThreeHundredSylow
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Transfer

/-!
# The action on a nonnormal Sylow five-subgroup at order 300

A normal five-complement would map trivially into the simple quotient
of order 60. Its order exceeds the order of the kernel.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

theorem order300_normalizer_moves {J : Type} [Group J] [Finite J]
    (hj : Nat.card J = 300) (P Q : Sylow 5 J) (hne : P ≠ Q) :
    ¬ normalizer (P : Set J) ≤ centralizer (P : Set J) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro hc
  rcases order_three_hundred_sylow_five_cases hj with ⟨T, ht, ht'⟩ | ⟨D, _, hD, ⟨e⟩⟩
  · let R : Sylow 5 J := Sylow.ofCard T (by rw [ht', hj]; decide +kernel)
    let : Unique (Sylow 5 J) := R.unique_of_normal ht
    exact hne (Subsingleton.elim _ _)
  let A := alternatingGroup (Fin 5)
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  let f : J →* A := e.toMonoidHom.comp (QuotientGroup.mk' D)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective D)
  have hk : f.ker = D := by
    ext x
    change e (QuotientGroup.mk' D x) = 1 ↔ x ∈ D
    rw [map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff x
  have ha : Nat.card A = 60 := by
    have h := card_ker_mul_card_of_surjective hf
    rw [hk, hD, hj] at h
    omega
  let K := (MonoidHom.transferSylow P hc).ker
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 12) hj (by decide)).2
  have hK : Nat.card K = 12 :=
    (MonoidHom.ker_transferSylow_isComplement' P hc).index_eq_card.symm.trans hi
  let : (K.map f).Normal := Normal.map inferInstance f hf
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.map f) with h | h
  · have hd := card_dvd_of_le ((Subgroup.map_eq_bot_iff (H := K)).mp h)
    rw [hk, hD, hK] at hd
    exact (by decide : ¬ 12 ∣ 5) hd
  · have hd := K.card_map_dvd f
    rw [h, card_top, ha, hK] at hd
    exact (by decide : ¬ 60 ∣ 12) hd

end Erdos1160
