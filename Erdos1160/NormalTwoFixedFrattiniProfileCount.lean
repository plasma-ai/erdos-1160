module

public import Erdos1160.NormalTwoFixedFrattiniPlaneCount
public import Erdos1160.TernaryMovingRotationCatalogue

import all Erdos1160.NormalTwoFixedFrattiniPlaneCount
import Erdos1160.BinaryTernaryMovingUniform
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Fixed-Frattini normal Sylow two profiles with arbitrary moving rank -/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- A split ternary extension with binary kernel of order `2 ^ (h + 2 * x)`.
The rotation fixes its Frattini subgroup pointwise, its displacement group
has rank `2 * x`, and the latter's Frattini subgroup has order `2 ^ w`. -/
def HasNormalTwoFixedFrattiniProfile (h x w : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ P : FiniteGrp.{0}, Nat.card P = 2 ^ (h + 2 * x) ∧
    ∃ ψ : Multiplicative (ZMod 3) →* MulAut P,
      Nonempty (G ≃* P ⋊[ψ] Multiplicative (ZMod 3)) ∧
      let α := ψ (Multiplicative.ofAdd 1)
      (∀ y ∈ frattini P, α y = y) ∧
        Group.rank (displacementSubgroup α) = 2 * x ∧
        Nat.card (frattini (displacementSubgroup α)) = 2 ^ w

private def threeActionOfCubeOne {M : Type} [Group M] (r : MulAut M) (hr : r ^ 3 = 1) :
    Multiplicative (ZMod 3) →* MulAut M where
  toFun z := r ^ z.toAdd.val
  map_one' := by change r ^ (0 : ZMod 3).val = 1; rw [ZMod.val_zero, pow_zero]
  map_mul' z t := by
    change r ^ (z.toAdd + t.toAdd).val = r ^ z.toAdd.val * r ^ t.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hr).symm

private theorem threeActionOfCubeOne_generator {M : Type} [Group M] (r : MulAut M)
    (hr : r ^ 3 = 1) : threeActionOfCubeOne r hr (Multiplicative.ofAdd 1) = r := by
  change r ^ (1 : ZMod 3).val = r
  rw [ZMod.val_one, pow_one]

private theorem three_action_eq_of_generator {M : Type} [Group M]
    (φ ψ : Multiplicative (ZMod 3) →* MulAut M)
    (h : φ (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1)) : φ = ψ := by
  apply MonoidHom.ext
  intro z
  have hz : (Multiplicative.ofAdd (1 : ZMod 3)) ^ z.toAdd.val = z := by
    apply Multiplicative.toAdd.injective
    change z.toAdd.val • (1 : ZMod 3) = z.toAdd
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [← hz, map_pow, map_pow, h]

set_option maxHeartbeats 700000 in
/-- The fixed group is counted up to isomorphism. For each marked displacement
model a homomorphism from its Frattini subgroup specifies the gluing. -/
theorem gWith_normal_two_fixed_frattini_profile_le (h x w : ℕ) :
    gWith (HasNormalTwoFixedFrattiniProfile h x w) (3 * 2 ^ (h + 2 * x)) ≤
      g (2 ^ h) * 2 ^ (w * x * x) * 2 ^ (w * h) := by
  classical
  obtain ⟨B, hB, hBfree⟩ := exists_fixedFree_binary_cube_one x
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ h}
  let : Fintype X := (classes_finite (2 ^ h)).fintype
  let T (j : X) : FiniteGrp.{0} := j.property.choose
  have hT (j : X) : Nat.card (T j) = 2 ^ h := j.property.choose_spec.1
  have hcls (j : X) : cls (T j) = j.val := j.property.choose_spec.2
  let Q := Higman.FixedTargetRotationModels B w
  let R := {i : Q // Nat.card (frattini (Higman.HG i.val.val)) = 2 ^ w}
  let M (i : R) := Higman.HG i.val.val.val
  let r (i : R) : MulAut (M i) := Higman.fixedTargetRotationModelAction i.val
  let _ (i : R) : Finite (M i) := Finite.of_equiv _ (Higman.equivProd i.val.val.val).symm
  let φ (i : R) : Multiplicative (ZMod 3) →* MulAut (M i) :=
    threeActionOfCubeOne (r i) i.val.property.choose_spec.1
  let J (j : X) (i : R) := frattini (M i) →* T j
  let _ (j : X) (i : R) : Finite (J j i) :=
    Finite.of_injective (fun f : J j i => (f : frattini (M i) → T j)) DFunLike.coe_injective
  let I := Σ j : X, Σ i : R, J j i
  let model (k : I) :=
    let _ : Finite (M k.2.1 ⋊[φ k.2.1] Multiplicative (ZMod 3)) :=
      Finite.of_equiv (M k.2.1 × Multiplicative (ZMod 3)) SemidirectProduct.equivProd.symm
    cls (FiniteGrp.of (normalTwoPlaneGluing (φ k.2.1) k.2.2))
  have hmodels : classesWith (HasNormalTwoFixedFrattiniProfile h x w) (3 * 2 ^ (h + 2 * x)) ⊆
      Set.range model := by
    rintro _ ⟨G, ⟨_, P, hP, ψ, ⟨e⟩, hfix, hr, hw⟩, rfl⟩
    let α := ψ (Multiplicative.ofAdd 1)
    let F := α.toMonoidHom.eqLocus (MonoidHom.id P)
    have hα3 : α ^ 3 = 1 := by
      dsimp only [α]
      rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
    have hp : IsPGroup 2 P := IsPGroup.of_card hP
    have hfixed : Nat.card F = 2 ^ h := by
      have hh := card_fixed_mul_two_pow_displacement_rank hp α hα3 hfix
      rw [hr, hP, pow_add] at hh
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hh
    let j : X := ⟨cls (FiniteGrp.of F), FiniteGrp.of F, hfixed, rfl⟩
    obtain ⟨eF⟩ := (cls_eq_iff _ _).mp (hcls j).symm
    obtain ⟨k, u, hu⟩ :=
      Higman.exists_displacementSubgroup_fixedTargetRotationModel hp α hα3 hfix hr hw B hB hBfree
    let i : R := ⟨k, (card_frattini_mulEquiv u).trans hw⟩
    obtain ⟨χ, glue, hχ, ⟨v⟩⟩ := exists_normalTwoPlaneGluing_with_rotation hp ψ hfix u.symm eF
    have hmark : χ (Multiplicative.ofAdd 1) = φ i (Multiplicative.ofAdd 1) := by
      rw [show φ i (Multiplicative.ofAdd 1) = r i from threeActionOfCubeOne_generator _ _]
      rw [hχ]
      apply MulEquiv.ext
      intro y
      change u.symm (displacementSubgroupAction α (u y)) = Higman.fixedTargetRotationModelAction k y
      rw [← hu y, u.symm_apply_apply]
    have heq := three_action_eq_of_generator _ _ hmark
    subst χ
    exact ⟨⟨j, i, glue⟩, ((cls_eq_iff G _).2 ⟨e.trans v⟩).symm⟩
  have hR : Nat.card R ≤ 2 ^ (w * x * x) :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (Higman.card_fixedTargetRotationModels_le B hB hBfree)
  have hJ (j : X) (i : R) : Nat.card (J j i) ≤ 2 ^ (w * h) := by
    calc
      _ ≤ (Nat.card (T j)) ^ Group.rank (frattini (M i)) :=
        card_monoidHom_le_card_pow_rank _ _
      _ ≤ (2 ^ h) ^ w := by
        rw [hT]
        exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (rank_le_of_card_two_pow _ i.property)
      _ = _ := by rw [← pow_mul, Nat.mul_comm h w]
  let : Fintype R := Fintype.ofFinite R
  have hrow (j : X) : Nat.card (Σ i : R, J j i) ≤ 2 ^ (w * x * x) * 2 ^ (w * h) := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : R, 2 ^ (w * h) := sum_le_sum fun i _ => hJ j i
      _ = Nat.card R * 2 ^ (w * h) := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ hR
  calc
    _ ≤ Nat.card I := (Set.ncard_le_ncard hmodels (Set.finite_range model)).trans
      (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)
    _ = ∑ j : X, Nat.card (Σ i : R, J j i) := Nat.card_sigma
    _ ≤ ∑ _ : X, 2 ^ (w * x * x) * 2 ^ (w * h) := sum_le_sum fun j _ => hrow j
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Nat.mul_assoc (g (2 ^ h)) _ _).symm

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_two_fixed_frattini_profile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_two_fixed_frattini_profile_le
