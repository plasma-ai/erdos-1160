module

public import Erdos1160.HigmanBadFamilies
import all Erdos1160.HigmanBadFamilies

/-!
# Counting quadratic charts with a normal cyclic direction

A basis change puts the direction on a coordinate vector. The diagonal
coefficient is free, and each off-diagonal entry of its row is either zero
or equal to the diagonal coefficient.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- The polarization along the direction takes values in the binary line
spanned by its quadratic value. -/
def NormalCyclicFourBadDirection (b : Idx d → Fin k → ZMod 2) (v : Fin d → ZMod 2) : Prop :=
  ∀ w, quad b (v + w) + quad b v + quad b w = 0 ∨
    quad b (v + w) + quad b v + quad b w = quad b v

private theorem rowIndex_diag (b : Idx d → Fin k → ZMod 2) (i : Fin d) :
    b (rowIndex i i) = quad b (Pi.single i 1) := by
  rw [← congrFun (decode_quad b) (rowIndex i i)]
  simp [rowIndex, decode]

private theorem rowIndex_eq_zero_or_diag {b : Idx d → Fin k → ZMod 2} {i j : Fin d}
    (h : NormalCyclicFourBadDirection b (Pi.single i 1)) (hij : j ≠ i) :
    b (rowIndex i j) = 0 ∨ b (rowIndex i j) = b (rowIndex i i) := by
  have hpolar :
      quad b (Pi.single i 1 + Pi.single j 1) + quad b (Pi.single i 1) + quad b (Pi.single j 1) =
        beta b (Pi.single i 1) (Pi.single j 1) + beta b (Pi.single j 1) (Pi.single i 1) := by
    rw [quad_add]
    funext l
    simp only [Pi.add_apply]
    rw [show ∀ x y z t : ZMod 2, x + y + z + t + x + y = (x + x) + (y + y) + (z + t) by
      intros
      abel]
    simp only [CharTwo.add_self_eq_zero, zero_add]
  have hrow :
      beta b (Pi.single i 1) (Pi.single j 1) + beta b (Pi.single j 1) (Pi.single i 1) =
        b (rowIndex i j) := by
    rw [beta_single, beta_single]
    by_cases hle : i ≤ j
    · have hnle : ¬ j ≤ i := fun hji => hij (le_antisymm hji hle)
      simp [rowIndex, hle, hnle]
    · simp [rowIndex, hle, le_of_not_ge hle]
  rw [rowIndex_diag b i, ← hrow, ← hpolar]
  exact h (Pi.single j 1)

private theorem card_normalCyclicFour_bad_at_single_le (i : Fin d) :
    Nat.card {b : Idx d → Fin k → ZMod 2 // NormalCyclicFourBadDirection b (Pi.single i 1)} ≤
      2 ^ (k * (d * (d + 1) / 2 - d) + k + (d - 1)) := by
  classical
  let S := (univ : Finset (Fin d)).image (rowIndex i)
  let R := {p : Idx d // p ∉ S}
  let J := {j : Fin d // j ≠ i}
  let encode (b : {b : Idx d → Fin k → ZMod 2 // NormalCyclicFourBadDirection b (Pi.single i 1)}) :
      (R → Fin k → ZMod 2) × (Fin k → ZMod 2) × (J → Bool) :=
    (fun p => b.val p.val, b.val (rowIndex i i), fun j => decide (b.val (rowIndex i j.val) = 0))
  have hinj : Function.Injective encode := by
    intro b c h
    have hdiag : b.val (rowIndex i i) = c.val (rowIndex i i) := congrArg (fun x => x.2.1) h
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ S
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hp
      rcases eq_or_ne j i with rfl | hji
      · exact hdiag
      · have hbit := congrFun (congrArg (fun x => x.2.2) h) (⟨j, hji⟩ : J)
        have hzero : b.val (rowIndex i j) = 0 ↔ c.val (rowIndex i j) = 0 :=
          decide_eq_decide.mp hbit
        by_cases hb : b.val (rowIndex i j) = 0
        · rw [hb, hzero.mp hb]
        · have hc := fun hc => hb (hzero.mpr hc)
          rw [(rowIndex_eq_zero_or_diag b.property hji).resolve_left hb,
            (rowIndex_eq_zero_or_diag c.property hji).resolve_left hc, hdiag]
    · exact congrFun (congrArg Prod.fst h) ⟨p, hp⟩
  have hR : Nat.card R = d * (d + 1) / 2 - d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun p => p ∈ S),
      card_idx, Fintype.card_coe, card_image_of_injective _ (rowIndex_injective _),
      card_univ, Fintype.card_fin]
  have hJ : Nat.card J = d - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilter : (univ.filter fun j : Fin d => j ≠ i) = univ.erase i := by
      ext j
      simp
    rw [hfilter, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hbool : Nat.card Bool = 2 := by simp
  calc
    _ ≤ Nat.card ((R → Fin k → ZMod 2) × (Fin k → ZMod 2) × (J → Bool)) :=
      Nat.card_le_card_of_injective encode hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun,
      Nat.card_fin, Nat.card_zmod, hbool, hR, hJ, ← pow_mul,
      pow_add, pow_add, mul_assoc]

/-- At a prescribed nonzero direction, a chart is determined by its
coefficients outside one row, the diagonal entry, and one bit for each
off-diagonal entry of that row. -/
theorem card_normalCyclicFour_bad_at_direction_le {v : Fin d → ZMod 2} (hv : v ≠ 0) :
    Nat.card {b : Idx d → Fin k → ZMod 2 // NormalCyclicFourBadDirection b v} ≤
      2 ^ (k * (d * (d + 1) / 2 - d) + k + (d - 1)) := by
  obtain ⟨i, A, hA⟩ := exists_addAut_apply_single hv
  obtain ⟨E, hE⟩ := exists_quadraticCoordinateEquiv A
  let rebase (b : Idx d → Fin k → ZMod 2) (p : Idx d) :=
    coefficientLinearMap b (E (Pi.single p 1))
  have hquad (b : Idx d → Fin k → ZMod 2) (w : Fin d → ZMod 2) :
      quad (rebase b) w = quad b (A w) := by
    rw [← coefficientLinearMap_quadraticCoordinates]
    change coefficientLinearMap (fun p =>
      (coefficientLinearMap b).comp E.toLinearMap (Pi.single p 1)) (quadraticCoordinates w) = _
    rw [coefficientLinearMap_of_single, LinearMap.comp_apply]
    change coefficientLinearMap b (E (quadraticCoordinates w)) = _
    rw [hE, coefficientLinearMap_quadraticCoordinates]
  let encode (b : {b : Idx d → Fin k → ZMod 2 // NormalCyclicFourBadDirection b v}) :
      {b : Idx d → Fin k → ZMod 2 // NormalCyclicFourBadDirection b (Pi.single i 1)} :=
    ⟨rebase b.val, by
      intro w
      simp only [hquad, map_add, hA]
      exact b.property (A w)⟩
  have hinj : Function.Injective encode := by
    intro b c h
    have hr : rebase b.val = rebase c.val := congrArg Subtype.val h
    have hq : quad b.val = quad c.val := by
      funext w
      obtain ⟨u, rfl⟩ := A.surjective w
      rw [← hquad, ← hquad, hr]
    apply Subtype.ext
    rw [← decode_quad b.val, ← decode_quad c.val, hq]
  exact (Nat.card_le_card_of_injective encode hinj).trans (card_normalCyclicFour_bad_at_single_le i)

open Classical in
/-- Sum the fixed-direction bounds over the nonzero directions. -/
theorem card_normalCyclicFour_bad_families_le (d k : ℕ) :
    #{b ∈ (univ : Finset (Idx d → Fin k → ZMod 2)) | ∃ v ≠ 0, NormalCyclicFourBadDirection b v} ≤
      (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d) + k + (d - 1)) := by
  classical
  let nonzero := (univ : Finset (Fin d → ZMod 2)).erase 0
  let badAt (v : Fin d → ZMod 2) := (univ : Finset (Idx d → Fin k → ZMod 2)).filter
    fun b => NormalCyclicFourBadDirection b v
  have hsub : {b ∈ (univ : Finset (Idx d → Fin k → ZMod 2)) | ∃ v ≠ 0, NormalCyclicFourBadDirection b v} ⊆
      nonzero.biUnion badAt := by
    intro b hb
    obtain ⟨v, hv, hbad⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩
  have hnonzero : #nonzero = 2 ^ d - 1 := by
    rw [show nonzero = univ.erase 0 from rfl, card_erase_of_mem (mem_univ _), card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  calc
    _ ≤ #(nonzero.biUnion badAt) := card_le_card hsub
    _ ≤ ∑ v ∈ nonzero, #(badAt v) := card_biUnion_le
    _ ≤ ∑ _v ∈ nonzero, 2 ^ (k * (d * (d + 1) / 2 - d) + k + (d - 1)) := by
      refine sum_le_sum fun v hv => ?_
      rw [show #(badAt v) = Nat.card {b : Idx d → Fin k → ZMod 2 // NormalCyclicFourBadDirection b v} by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]]
      exact card_normalCyclicFour_bad_at_direction_le (mem_erase.mp hv).1
    _ = _ := by simp [sum_const, hnonzero]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_normalCyclicFour_bad_families_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_normalCyclicFour_bad_families_le
