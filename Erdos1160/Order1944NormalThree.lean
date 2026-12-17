module

public import Erdos1160.NormalAbelianHallCount
public import Erdos1160.OrderTwoHundredFortyThree
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.OrderEight
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Normal Sylow three count at order 1944

A normal Sylow three subgroup of order 243 has an order-eight complement.
The Frattini coordinates bound the action count. The one elementary
abelian kernel class is counted separately.
-/

@[expose] public section

namespace Erdos1160

local instance order1944Normal_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order1944Normal_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private abbrev Elementary243 := Multiplicative (Fin 5 → ZMod 3)

private theorem order243_sylow_two_mulAut_le (K : FiniteGrp.{0}) (hK : Nat.card K = 243)
    (S : Sylow 2 (MulAut K)) :
    Nat.card S ≤ 1024 ∧ (¬ Nonempty (K ≃* Elementary243) → Nat.card S ≤ 512) := by
  have hp : IsPGroup 3 K := IsPGroup.of_card (n := 5) hK
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hp
  have hd : d ≤ 5 := by
    have h := prime_frattini_dimension_dvd_card e
    rw [hK] at h
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp h
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding (by decide : 3 ≠ 2) hp S e
  have hST := Nat.card_le_card_of_injective f hf
  have hT : Nat.card T ≤ 1024 ∧ (d ≤ 4 → Nat.card T ≤ 512) := by
    rw [T.card_eq_multiplicity, Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
    interval_cases d <;> decide +kernel
  refine ⟨hST.trans hT.1, fun hne => hST.trans (hT.2 ?_)⟩
  by_contra! hl
  have h5 : d = 5 := by omega
  subst d
  have hQ : Nat.card (K ⧸ frattini K) = Nat.card K := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
      Nat.card_fin, Nat.card_zmod, hK]
    decide
  let q := QuotientGroup.mk' (frattini K)
  have hq : Function.Bijective q := (Nat.bijective_iff_surjective_and_card q).mpr
    ⟨QuotientGroup.mk'_surjective _, hQ.symm⟩
  exact hne ⟨(MulEquiv.ofBijective q hq).trans e⟩

private theorem gWith_elementary243_le : gWith (fun K => Nonempty (K ≃* Elementary243)) 243 ≤ 1 := by
  have hs : classesWith (fun K => Nonempty (K ≃* Elementary243)) 243 ⊆
      {cls (FiniteGrp.of Elementary243)} := by
    rintro _ ⟨K, ⟨_, ⟨e⟩⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff _ _).mpr ⟨e⟩)
  exact (Set.ncard_le_ncard hs (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

private theorem gWith_non_elementary243_le :
    gWith (fun K => ¬ Nonempty (K ≃* Elementary243)) 243 ≤ 16095 :=
  (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans g_order243_le

/-- At most 10,806,540,369,920 groups of order 1944 have a normal Sylow
three subgroup. -/
theorem gWith_order1944_normal_three_le :
    gWith (HasNormalSubgroupWith (fun _ => True) 243) 1944 ≤ 10806540369920 := by
  let A := fun K : FiniteGrp.{0} => Nonempty (K ≃* Elementary243)
  let B := fun K : FiniteGrp.{0} => ¬ A K
  have hCover : classesWith (HasNormalSubgroupWith (fun _ => True) 243) 1944 ⊆
      classesWith (HasNormalSubgroupWith A 243) 1944 ∪
        classesWith (HasNormalSubgroupWith B 243) 1944 := by
    rintro _ ⟨G, ⟨hG, K, hkn, _, hK⟩, rfl⟩
    by_cases h : A (FiniteGrp.of K)
    · exact Or.inl ⟨G, ⟨hG, K, hkn, h, hK⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, K, hkn, h, hK⟩, rfl⟩
  have hA := normal_hall_classes_le_of_prime_power_complement A (p := 2) (B := 1024) 3
    (by decide : 0 < 243) (by decide) (fun K hK _ S => (order243_sylow_two_mulAut_le K hK S).1)
  have hB := normal_hall_classes_le_of_prime_power_complement B (p := 2) (B := 512) 3
    (by decide : 0 < 243) (by decide) (fun K hK hn S => (order243_sylow_two_mulAut_le K hK S).2 hn)
  have hgA := hA.trans (Nat.mul_le_mul gWith_elementary243_le
    (Nat.mul_le_mul_right (1024 ^ 3) g_eight_le_five))
  have hgB := hB.trans (Nat.mul_le_mul gWith_non_elementary243_le
    (Nat.mul_le_mul_right (512 ^ 3) g_eight_le_five))
  calc
    _ ≤ _ := Set.ncard_le_ncard hCover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ 1 * (5 * 1024 ^ 3) + 16095 * (5 * 512 ^ 3) := Nat.add_le_add hgA hgB
    _ ≤ 10806540369920 := by decide

end Erdos1160

/-- info: 'Erdos1160.gWith_order1944_normal_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1944_normal_three_le
