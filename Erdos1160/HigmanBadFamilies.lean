module

public import Erdos1160.HigmanCount
public import Erdos1160.HigmanQuadraticLift

/-!
# Quadratic families with a nonzero radical direction

Changing basis puts a prescribed nonzero direction on a unit vector.
A radical direction then forces every coefficient involving that index to
vanish. Summing over the possible nonzero directions bounds the families
with a nonzero quadratic radical.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- A direction is in the quadratic radical if the value on it vanishes and
translation along it preserves all values. -/
def BadQuadraticDirection (b : Idx d → Fin k → ZMod 2) (v : Fin d → ZMod 2) : Prop :=
  quad b v = 0 ∧ ∀ w, quad b (v + w) = quad b w

private theorem exists_addAut_apply_single {v : Fin d → ZMod 2} (hv : v ≠ 0) :
    ∃ (i : Fin d) (A : AddAut (Fin d → ZMod 2)), A (Pi.single i 1) = v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hvi : v i = 1 := (zmod_two_cases (v i)).resolve_left hi
  let e : Fin d → ZMod 2 := Pi.single i 1
  have hei : e i = 1 := Pi.single_eq_same i 1
  let f (w : Fin d → ZMod 2) : Fin d → ZMod 2 := w + (w i) • (v + e)
  have hcoord (w : Fin d → ZMod 2) : (f w) i = w i := by
    simp [f, hvi, hei, Pi.smul_apply, smul_eq_mul, CharTwo.add_self_eq_zero]
  have hinv : Function.Involutive f := by
    intro w
    change f w + (f w) i • (v + e) = w
    rw [hcoord]
    change (w + w i • (v + e)) + w i • (v + e) = w
    rw [add_assoc]
    have hzero : w i • (v + e) + w i • (v + e) = 0 := by
      funext j
      exact CharTwo.add_self_eq_zero ((w i • (v + e)) j)
    rw [hzero, add_zero]
  let A : AddAut (Fin d → ZMod 2) :=
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' := by
        intro x y
        simp only [f, Pi.add_apply, add_smul]
        abel }
  refine ⟨i, A, ?_⟩
  change e + e i • (v + e) = v
  rw [hei, one_smul, ← add_assoc, add_comm e v, add_assoc]
  have hzero : e + e = 0 := by
    funext j
    exact CharTwo.add_self_eq_zero (e j)
  rw [hzero, add_zero]

private def rowIndex (i j : Fin d) : Idx d :=
  if hij : i ≤ j then ⟨(i, j), hij⟩ else ⟨(j, i), le_of_not_ge hij⟩

private theorem rowIndex_injective (i : Fin d) : Function.Injective (rowIndex i) := by
  let other (p : Idx d) : Fin d := if p.val.1 = i then p.val.2 else p.val.1
  apply Function.LeftInverse.injective (g := other)
  intro j
  by_cases hij : i ≤ j
  · simp [other, rowIndex, hij]
  · have hji : j ≠ i := fun he => hij (he ▸ le_rfl)
    simp [other, rowIndex, hij, hji]

private theorem rowIndex_eq_zero {b : Idx d → Fin k → ZMod 2} {i : Fin d}
    (h : BadQuadraticDirection b (Pi.single i 1)) (j : Fin d) :
    b (rowIndex i j) = 0 := by
  rw [← congrFun (decode_quad b) (rowIndex i j)]
  rcases eq_or_ne i j with rfl | hij
  · simp [rowIndex, decode, h.1]
  · by_cases hle : i ≤ j
    · simp [rowIndex, hle, decode, hij, h.1, h.2]
    · have hs := h.2 (Pi.single j 1)
      rw [add_comm] at hs
      simp [rowIndex, hle, decode, hij.symm, h.1, hs]

private theorem card_bad_at_single_le (i : Fin d) :
    Nat.card {b : Idx d → Fin k → ZMod 2 // BadQuadraticDirection b (Pi.single i 1)} ≤
      2 ^ (k * (d * (d + 1) / 2 - d)) := by
  classical
  let S := (univ : Finset (Fin d)).image (rowIndex i)
  let R := {p : Idx d // p ∉ S}
  let encode (b : {b : Idx d → Fin k → ZMod 2 // BadQuadraticDirection b (Pi.single i 1)})
      (p : R) := b.val p.val
  have hinj : Function.Injective encode := by
    intro b c h
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ S
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hp
      rw [rowIndex_eq_zero b.property, rowIndex_eq_zero c.property]
    · exact congrFun h ⟨p, hp⟩
  have hR : Nat.card R = d * (d + 1) / 2 - d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun p => p ∈ S),
      card_idx, Fintype.card_coe, card_image_of_injective _ (rowIndex_injective _),
      card_univ, Fintype.card_fin]
  calc
    _ ≤ Nat.card (R → Fin k → ZMod 2) := Nat.card_le_card_of_injective encode hinj
    _ = _ := by rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, hR, ← pow_mul]

/-- At a prescribed nonzero direction, the families in its quadratic radical
have at most `k (D - d)` free binary coefficients. -/
theorem card_bad_at_direction_le {v : Fin d → ZMod 2} (hv : v ≠ 0) :
    Nat.card {b : Idx d → Fin k → ZMod 2 // BadQuadraticDirection b v} ≤
      2 ^ (k * (d * (d + 1) / 2 - d)) := by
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
  let encode (b : {b : Idx d → Fin k → ZMod 2 // BadQuadraticDirection b v}) :
      {b : Idx d → Fin k → ZMod 2 // BadQuadraticDirection b (Pi.single i 1)} :=
    ⟨rebase b.val, by
      constructor
      · rw [hquad, hA]
        exact b.property.1
      · intro w
        rw [hquad, hquad, map_add, hA]
        exact b.property.2 (A w)⟩
  have hinj : Function.Injective encode := by
    intro b c h
    have hr : rebase b.val = rebase c.val := congrArg Subtype.val h
    have hq : quad b.val = quad c.val := by
      funext w
      obtain ⟨u, rfl⟩ := A.surjective w
      rw [← hquad, ← hquad, hr]
    apply Subtype.ext
    rw [← decode_quad b.val, ← decode_quad c.val, hq]
  exact (Nat.card_le_card_of_injective encode hinj).trans (card_bad_at_single_le i)

open Classical in
/-- At most `(2^d - 1) * 2^(k(D-d))` families have a nonzero direction
in their quadratic radical. -/
theorem card_bad_quadratic_families_le (d k : ℕ) :
    #{b ∈ (univ : Finset (Idx d → Fin k → ZMod 2)) | ∃ v ≠ 0, BadQuadraticDirection b v} ≤
      (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d)) := by
  classical
  let nonzero := (univ : Finset (Fin d → ZMod 2)).erase 0
  let badAt (v : Fin d → ZMod 2) := (univ : Finset (Idx d → Fin k → ZMod 2)).filter
    fun b => BadQuadraticDirection b v
  have hsub : {b ∈ (univ : Finset (Idx d → Fin k → ZMod 2)) | ∃ v ≠ 0, BadQuadraticDirection b v} ⊆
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
    _ ≤ ∑ _v ∈ nonzero, 2 ^ (k * (d * (d + 1) / 2 - d)) := by
      refine sum_le_sum fun v hv => ?_
      rw [show #(badAt v) = Nat.card {b : Idx d → Fin k → ZMod 2 // BadQuadraticDirection b v} by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]]
      exact card_bad_at_direction_le (mem_erase.mp hv).1
    _ = _ := by simp [sum_const, hnonzero]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_bad_at_direction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_bad_at_direction_le

/-- info: 'Erdos1160.Higman.card_bad_quadratic_families_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_bad_quadratic_families_le
