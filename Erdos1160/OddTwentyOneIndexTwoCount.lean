module

public import Erdos1160.CyclicTwoExtensionCount
public import Erdos1160.OddTwentyOneSmallCoreCount

import Erdos1160.BinaryCharacteristicAutomorphism
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.RestrictedKernelCount

/-!
# Counting index-two extensions over the order-168 quotient family
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOneIndexTwoPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneIndexTwoPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The Sylow seven normalizer supplies two generators, and any element
outside it completes a generating set for the group of order 168. -/
theorem rank_le_three_of_card_168_eight_sylow_seven {Q : Type*} [Group Q] [Finite Q]
    (hQ : Nat.card Q = 168) (h8 : Nat.card (Sylow 7 Q) = 8) : Group.rank Q ≤ 3 := by
  classical
  let P : Sylow 7 Q := Classical.choice inferInstance
  let H := Subgroup.normalizer (P : Set Q)
  have hidx : H.index = 8 := P.card_eq_index_normalizer.symm.trans h8
  have hH : Nat.card H = 21 := by
    have h := H.card_mul_index
    rw [hidx, hQ] at h
    omega
  have hne : H ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hidx; contradiction
  obtain ⟨t, ht⟩ : ∃ t : Q, t ∉ H := not_forall.mp fun hall =>
    hne ((Subgroup.eq_top_iff' H).2 hall)
  obtain ⟨Z, hZcard, hZgen⟩ := Group.rank_spec H
  let A := Z.image H.subtype
  have hA : Subgroup.closure (A : Set Q) = H := by
    rw [show (A : Set Q) = H.subtype '' (Z : Set H) from Finset.coe_image,
      ← MonoidHom.map_closure, hZgen, Subgroup.map_top, Subgroup.range_subtype]
  let B := insert t A
  have hB : Subgroup.closure (B : Set Q) = ⊤ := by
    have hgen := closure_union_normalizer_sylow_seven_eq_top hQ P h8 t ht
    have hset : (B : Set Q) = (A : Set Q) ∪ {t} := by
      rw [Finset.coe_insert, Set.union_comm, Set.singleton_union]
    rw [hset, Subgroup.closure_union, hA]
    simpa only [H, Subgroup.closure_union, Subgroup.closure_eq] using hgen
  have hZ : Z.card ≤ 2 := hZcard.trans_le (rank_le_two_of_card_twenty_one hH)
  have hAcard : A.card ≤ Z.card := Finset.card_image_le
  have hBcard : B.card ≤ A.card + 1 := Finset.card_insert_le _ _
  exact (Group.rank_le hB).trans (by omega)

/-- The index-two kernel has a characteristic binary subgroup whose
quotient has order 168 and eight Sylow seven subgroups. -/
def OddTwentyOneIndexTwoKernel (r : ℕ) (L : FiniteGrp.{0}) : Prop :=
  ∃ (K : Subgroup L) (hK : K.Characteristic), letI := hK
    Nat.card K = 2 ^ r ∧ Nat.card (L ⧸ K) = 168 ∧ Nat.card (Sylow 7 (L ⧸ K)) = 8

/-- A cyclic extension of order two of a group with an order-168 quotient. -/
def OddTwentyOneIndexTwoFamily (r : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ L : FiniteGrp.{0}, Nat.card L = 168 * 2 ^ r ∧ OddTwentyOneIndexTwoKernel r L ∧
    Nonempty (GroupExtension L E (CyclicPrime 2))

private theorem oddTwentyOneIndexTwoKernel_small_core {r : ℕ} {L : FiniteGrp.{0}}
    (hL : OddTwentyOneIndexTwoKernel r L) : OddTwentyOneSmallCoreQuotientFamily r L := by
  obtain ⟨K, hKchar, hK, hQ, h8⟩ := hL
  let : K.Characteristic := hKchar
  refine ⟨FiniteGrp.of (L ⧸ K), hQ, h8, ?_⟩
  exact hK ▸ extensionOfKernelOrder_of_quotient K (MulEquiv.refl (L ⧸ K))

private theorem card_binary_aut_mul_card_le (r : ℕ) (L : FiniteGrp.{0})
    (hL : Nat.card L = 168 * 2 ^ r) (h : OddTwentyOneIndexTwoKernel r L)
    (P : Sylow 2 (MulAut L)) :
    Nat.card P * Nat.card L ≤ 2 ^ (r.choose 2 + 4 * r + 32) := by
  obtain ⟨K, hKchar, hK, hQ, h8⟩ := h
  let : K.Characteristic := hKchar
  have hRank := rank_le_three_of_card_168_eight_sylow_seven hQ h8
  have hA : Nat.card (MulAut (L ⧸ K)) ≤ (2 : ℕ) ^ 24 := calc
    _ ≤ Nat.card (L ⧸ K) ^ Group.rank (L ⧸ K) := card_mulAut_le_card_pow_rank _
    _ ≤ 168 ^ 3 := by
      rw [hQ]
      exact Nat.pow_le_pow_right (by decide) hRank
    _ ≤ _ := by decide
  have hP := card_sylow_two_mulAut_le_of_characteristic_binary K hK P
  have hL' : Nat.card L ≤ (2 : ℕ) ^ (r + 8) := by
    rw [hL, pow_add, Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_right _ (by decide : 168 ≤ 2 ^ 8)
  calc
    _ ≤ (2 ^ (r.choose 2 + r * Group.rank (L ⧸ K)) * Nat.card (MulAut (L ⧸ K))) *
          Nat.card L := Nat.mul_le_mul_right _ hP
    _ ≤ (2 ^ (r.choose 2 + 3 * r) * 2 ^ 24) * 2 ^ (r + 8) := by
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ hA) hL'
      apply Nat.pow_le_pow_right (by decide)
      rw [mul_comm 3 r]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hRank) _
    _ = _ := by
      rw [← pow_add, ← pow_add]
      have he : r.choose 2 + 3 * r + 24 + (r + 8) = r.choose 2 + 4 * r + 32 := by omega
      rw [he]

/-- The index-two lift records a Sylow-two automorphism and one square.
The characteristic binary subgroup controls the automorphism count. -/
theorem gWith_odd_twenty_one_index_two_family_le (r : ℕ) :
    gWith (OddTwentyOneIndexTwoFamily r) (2 ^ r * 336) ≤
      g (2 ^ r) * 2 ^ (r * r + r.choose 2 + 32 * r + 48) := by
  have hcount : gWith (OddTwentyOneIndexTwoFamily r) (2 ^ r * 336) ≤
      gWith (OddTwentyOneIndexTwoKernel r) (168 * 2 ^ r) * 2 ^ (r.choose 2 + 4 * r + 32) := by
    apply gWith_by_restricted_kernel_le
    · rintro L L' E e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro L hL hP
      let S : Sylow 2 (MulAut L) := Classical.choice inferInstance
      have he : 2 * Nat.card L = 2 ^ r * 336 := by rw [hL, ← mul_assoc, mul_comm]; rfl
      rw [← he]
      exact (gWith_cyclicTwo_fixed_kernel_le L S).trans (card_binary_aut_mul_card_le r L hL hP S)
  have hkernel : gWith (OddTwentyOneIndexTwoKernel r) (168 * 2 ^ r) ≤
      g (2 ^ r) * 2 ^ (r * r + 28 * r + 16) := by
    rw [mul_comm]
    apply le_trans ?_ (gWith_odd_twenty_one_small_core_quotient_le r)
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    exact fun L hL => ⟨hL.1, oddTwentyOneIndexTwoKernel_small_core hL.2⟩
  calc
    _ ≤ _ := hcount
    _ ≤ (g (2 ^ r) * 2 ^ (r * r + 28 * r + 16)) * 2 ^ (r.choose 2 + 4 * r + 32) :=
      Nat.mul_le_mul_right _ hkernel
    _ = _ := by
      rw [mul_assoc, ← pow_add]
      have he : r * r + 28 * r + 16 + (r.choose 2 + 4 * r + 32) =
          r * r + r.choose 2 + 32 * r + 48 := by omega
      rw [he]

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_twenty_one_index_two_family_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_twenty_one_index_two_family_le
