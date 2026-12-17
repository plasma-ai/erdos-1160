module

public import Erdos1160.BinaryCharacteristicAutomorphism
public import Erdos1160.NormalAbelianHallCount
public import Erdos1160.NormalPrime

/-!
# Split extensions by a cyclic group of order three
-/

@[expose] public section

namespace Erdos1160

/-- In a fixed kernel family, the split order-three extensions are counted
by the three-part of the kernel automorphism group. -/
theorem gWith_cyclicThree_split_classes_le_of_sylow_bound
    (P : FiniteGrp.{0} → Prop) (b n B : ℕ)
    (hB : ∀ L : FiniteGrp.{0}, Nat.card L = b → P L →
      ∀ S : Sylow 3 (MulAut L), Nat.card S ≤ B) :
    gWith (fun E => ∃ L : FiniteGrp.{0}, Nat.card L = b ∧ P L ∧
      ∃ φ : CyclicPrime 3 →* MulAut L, Nonempty (E ≃* L ⋊[φ] CyclicPrime 3)) n ≤
      gWith P b * B := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F (L E : FiniteGrp.{0}) :=
    ∃ φ : CyclicPrime 3 →* MulAut L, Nonempty (E ≃* L ⋊[φ] CyclicPrime 3)
  refine gWith_by_restricted_kernel_le P F b n B ?_ ?_
  · rintro L L' E e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) e.symm
      (MulEquiv.refl (CyclicPrime 3)))⟩⟩
  · intro L hL hP
    let : Finite (MulAut L) :=
      Finite.of_injective (fun a : MulAut L => (a : L → L)) DFunLike.coe_injective
    let C := FiniteGrp.of (CyclicPrime 3)
    let S : Sylow 3 (MulAut L) := default
    let : Finite (C →* S) :=
      Finite.of_injective (fun a : C →* S => (a : C → S)) DFunLike.coe_injective
    have hC : Nat.card C = 3 := by
      change Nat.card (CyclicPrime 3) = 3
      simp [CyclicPrime]
    have hCp : IsPGroup 3 C := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hC)
    have hRankC := rank_le_of_card_prime_pow C Nat.prime_three (a := 1)
      (by simpa only [pow_one] using hC)
    have hCount : Nat.card (C →* S) ≤ B := by
      calc
        _ ≤ Nat.card S ^ Group.rank C := card_monoidHom_le_pow_rank
        _ ≤ Nat.card S ^ 1 := Nat.pow_le_pow_right Nat.card_pos hRankC
        _ ≤ B := by rw [pow_one]; exact hB L hL hP S
    exact gWith_fixed_semidirect_le_of_representatives L C n B
      (fun ψ : C →* S => S.toSubgroup.subtype.comp ψ) hCount (exists_action_in_sylow hCp S)

/-- A split extension of a counted kernel with a characteristic binary
subgroup of quotient order 72 has the indicated action bound. -/
theorem gWith_cyclicThree_split_classes_le_of_characteristic_binary_exact
    (P : FiniteGrp.{0} → Prop) (r : ℕ)
    (hchar : ∀ L : FiniteGrp.{0}, Nat.card L = 72 * 2 ^ r → P L →
      ∃ K : Subgroup L, K.Characteristic ∧ Nat.card K = 2 ^ r ∧ Nat.card (L ⧸ K) = 72) :
    gWith (fun E => ∃ L : FiniteGrp.{0}, Nat.card L = 72 * 2 ^ r ∧ P L ∧
      ∃ φ : CyclicPrime 3 →* MulAut L, Nonempty (E ≃* L ⋊[φ] CyclicPrime 3)) (216 * 2 ^ r) ≤
      gWith P (72 * 2 ^ r) * (3 ^ r * 72 ^ 72) := by
  apply gWith_cyclicThree_split_classes_le_of_sylow_bound
  intro L hL hP S
  obtain ⟨K, hKchar, hK, hQ⟩ := hchar L hL hP
  let : K.Characteristic := hKchar
  have hA : Nat.card (MulAut (L ⧸ K)) ≤ 72 ^ 72 := by
    calc
      _ ≤ Nat.card ((L ⧸ K) → L ⧸ K) := Nat.card_le_card_of_injective
        (fun a : MulAut (L ⧸ K) => (a : (L ⧸ K) → L ⧸ K)) DFunLike.coe_injective
      _ = _ := by rw [Nat.card_fun, hQ]
  exact (card_sylow_three_mulAut_le_of_characteristic_binary K hK S).trans
    (Nat.mul_le_mul_left _ hA)

/-- Write the split order-three extension bound as a power of two. -/
theorem gWith_cyclicThree_split_classes_le_of_characteristic_binary
    (P : FiniteGrp.{0} → Prop) (r : ℕ)
    (hchar : ∀ L : FiniteGrp.{0}, Nat.card L = 72 * 2 ^ r → P L →
      ∃ K : Subgroup L, K.Characteristic ∧ Nat.card K = 2 ^ r ∧ Nat.card (L ⧸ K) = 72) :
    gWith (fun E => ∃ L : FiniteGrp.{0}, Nat.card L = 72 * 2 ^ r ∧ P L ∧
      ∃ φ : CyclicPrime 3 →* MulAut L, Nonempty (E ≃* L ⋊[φ] CyclicPrime 3)) (216 * 2 ^ r) ≤
      gWith P (72 * 2 ^ r) * 2 ^ (2 * r + 504) := by
  refine (gWith_cyclicThree_split_classes_le_of_characteristic_binary_exact P r hchar).trans
    (Nat.mul_le_mul_left _ ?_)
  have h72 : (72 : ℕ) ^ 72 ≤ 2 ^ 504 := by
    calc
      _ ≤ (128 : ℕ) ^ 72 := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]
  calc
    _ ≤ 4 ^ r * 2 ^ 504 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) h72
    _ = _ := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]

end Erdos1160

/-- info: 'Erdos1160.gWith_cyclicThree_split_classes_le_of_characteristic_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_cyclicThree_split_classes_le_of_characteristic_binary
