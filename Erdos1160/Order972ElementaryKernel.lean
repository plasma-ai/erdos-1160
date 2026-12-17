module

public import Erdos1160.Order972ElementaryActions

import all Erdos1160.OrderThreeHundredTwentyFourActions
import Erdos1160.AbelianExtensionSylowCount
import Erdos1160.PrimeMatrixActionCount
import Erdos1160.SylowCore

/-!
# Extensions with elementary kernel of order 81

An alternating quotient has a Sylow three subgroup of index four.
The normalized action and a cube coordinate over that subgroup
determine the extension.
-/

@[expose] public section

namespace Erdos1160

/-- For the elementary abelian kernel, the alternating quotient contributes
at most 159,668,496 classes at order 972. -/
theorem gWith_order972_elementary_kernel_le :
    gWith (fun G => Nonempty (GroupExtension (Multiplicative (Fin 4 → ZMod 3)) G
      (alternatingGroup (Fin 4)))) 972 ≤ 159668496 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := Multiplicative (Fin 4 → ZMod 3)
  let Q := alternatingGroup (Fin 4)
  have hN : Nat.card N = 81 := by
    change Nat.card (Fin 4 → ZMod 3) = 81
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rfl
  have hQ : Nat.card Q = 12 := alternatingGroup.card_of_card_eq_four (by simp)
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hS := card_square_one_sylow_two_order_eighty_one_le (FiniteGrp.of N) hN S
  have hT (T : Sylow 3 (MulAut N)) : Nat.card T ≤ 729 :=
    (card_sylow_mulAut_prime_coordinates T).trans_le (by decide)
  obtain ⟨C, hC, hcover⟩ := exists_order972_alternating_action_cover S hS
    (by decide) hT (by decide)
  let P : Sylow 3 Q := default
  have hP : Nat.card P = 3 ∧ P.index = 4 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 4) hQ (by decide)
  have hcop : (Nat.card N).Coprime P.index := by rw [hN, hP.2]; decide
  have h := gWith_abelian_extension_le_of_action_cover N Q P.toSubgroup (p := 3) (n := 1)
    hP.1 hcop C (fun _ E => hcover E.quotientAction)
  rw [hN, hQ] at h
  exact h.trans (Nat.mul_le_mul_right _ hC)

end Erdos1160

/-- info: 'Erdos1160.gWith_order972_elementary_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order972_elementary_kernel_le
