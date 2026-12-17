module

public import Erdos1160.ProjectiveLinearTwoOrder
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! # A quadratic census for projective special linear groups of every rank -/

@[expose] public section

open scoped MatrixGroups LinearAlgebra.Projectivization
open Finset

namespace Erdos1160

/-- The projective special linear group over a finite field of the indicated order. -/
def IsProjectiveSpecialLinearModel (r q : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (F : Type) (f : Field F),
    letI := f
    Nat.card F = q ∧ Nonempty (PSL(r, F) ≃* G)

/-- A projective special linear group in dimension at least two over a finite field. -/
def IsProjectiveSpecialLinearType (G : FiniteGrp.{0}) : Prop :=
  ∃ r q, 2 ≤ r ∧ 2 ≤ q ∧ IsProjectiveSpecialLinearModel r q G

/-- Both parameters are bounded by the degree of the transitive projective point action. -/
theorem projectiveSpecialLinear_parameters_le_card (r : ℕ) (hr : 2 ≤ r) (F : Type) [Field F] [Finite F] :
    r ≤ Nat.card PSL(r, F) ∧ Nat.card F ≤ Nat.card PSL(r, F) := by
  classical
  let X := ℙ F (Fin r → F)
  have hX : Nat.card X = ∑ i ∈ range r, Nat.card F ^ i :=
    Projectivization.card_of_finrank F (Fin r → F) (by simp)
  have hrX : r ≤ Nat.card X := by
    rw [hX]
    calc
      r = ∑ _ ∈ range r, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_pow _ _ Nat.card_pos
  have hqX : Nat.card F ≤ Nat.card X := by
    rw [hX]
    simpa only [pow_one] using (single_le_sum (f := fun i => Nat.card F ^ i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 1 < r)))
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card X by omega)).1
  have hbound := Nat.card_le_card_of_surjective (fun g : PSL(r, F) => g • x) (fun y => MulAction.exists_smul_eq _ x y)
  exact ⟨hrX.trans hbound, hqX.trans hbound⟩

private noncomputable def projectiveSpecialLinearEquivOfFieldEquiv (r : ℕ)
    {F K : Type*} [Field F] [Field K] (e : F ≃+* K) : PSL(r, F) ≃* PSL(r, K) := by
  let forward : SL(r, F) →* SL(r, K) := Matrix.SpecialLinearGroup.map e.toRingHom
  let backward : SL(r, K) →* SL(r, F) := Matrix.SpecialLinearGroup.map e.symm.toRingHom
  let t : SL(r, F) ≃* SL(r, K) :=
    { forward with
      invFun := backward
      left_inv := fun A => by
        apply Subtype.ext
        ext i j
        exact e.symm_apply_apply (A i j)
      right_inv := fun A => by
        apply Subtype.ext
        ext i j
        exact e.apply_symm_apply (A i j) }
  exact QuotientGroup.congr _ _ t (Subgroup.map_center_eq t)

/-- Equal parameters over possibly different field models determine the same abstract group. -/
theorem projectiveSpecialLinearModel_mulEquiv_of_parameters {r q : ℕ} {G H : FiniteGrp.{0}}
    (hq : 0 < q) (hG : IsProjectiveSpecialLinearModel r q G) (hH : IsProjectiveSpecialLinearModel r q H) :
    Nonempty (G ≃* H) := by
  classical
  obtain ⟨F, f, hF, ⟨eG⟩⟩ := hG
  obtain ⟨K, k, hK, ⟨eH⟩⟩ := hH
  let : Field F := f
  let : Field K := k
  let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
  let : Finite K := (Nat.card_pos_iff.mp (show 0 < Nat.card K by omega)).2
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  have hcard : Fintype.card F = Fintype.card K := by simpa only [← Nat.card_eq_fintype_card] using hF.trans hK.symm
  let e := projectiveSpecialLinearEquivOfFieldEquiv r (FiniteField.ringEquivOfCardEq hcard)
  exact ⟨(eG.symm.trans e).trans eH⟩

/-- Each pair of dimension and field order contributes at most one isomorphism class. -/
theorem gWith_projectiveSpecialLinearModel_le_one (r q d : ℕ) (hq : 0 < q) :
    gWith (IsProjectiveSpecialLinearModel r q) d ≤ 1 := by
  apply (Set.ncard_le_one_iff (classesWith_finite _ d)).mpr
  rintro _ _ ⟨G, ⟨_, hG⟩, rfl⟩ ⟨H, ⟨_, hH⟩, rfl⟩
  exact (cls_eq_iff G H).mpr (projectiveSpecialLinearModel_mulEquiv_of_parameters hq hG hH)

/-- At group order d the complete projective special linear family has at most d squared types. -/
theorem gWith_projectiveSpecialLinearType_le_sq (d : ℕ) : gWith IsProjectiveSpecialLinearType d ≤ d ^ 2 := by
  classical
  let A (i : Fin d × Fin d) := IsProjectiveSpecialLinearModel (i.1.val + 1) (i.2.val + 1)
  calc
    _ ≤ ∑ i, gWith (A i) d := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro G hG ⟨r, q, hr, hq, F, f, hF, ⟨e⟩⟩
      let : Field F := f
      let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
      obtain ⟨hrd, hqd⟩ := projectiveSpecialLinear_parameters_le_card r hr F
      rw [Nat.card_congr e.toEquiv, hG] at hrd hqd
      rw [hF] at hqd
      let i : Fin d × Fin d := (⟨r - 1, by omega⟩, ⟨q - 1, by omega⟩)
      refine ⟨i, ?_⟩
      change IsProjectiveSpecialLinearModel (r - 1 + 1) (q - 1 + 1) G
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.sub_add_cancel (by omega : 1 ≤ q)]
      exact ⟨F, f, hF, ⟨e⟩⟩
    _ ≤ ∑ _ : Fin d × Fin d, 1 := sum_le_sum fun i _ => gWith_projectiveSpecialLinearModel_le_one _ _ _ (Nat.succ_pos _)
    _ = _ := by simp [pow_two]

end Erdos1160

/-- info: 'Erdos1160.gWith_projectiveSpecialLinearType_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_projectiveSpecialLinearType_le_sq
