module

public import Erdos1160.Classes
public import Erdos1160.OrderTwentySevenChart
import Erdos1160.OrderTwentySevenStructure
import Mathlib.Tactic.FinCases

/-!
# Two nonabelian groups of order twenty-seven and their involutions

The two normalized charts define groups on triples in `Fin 3`. Every cube in the
first group is the identity, while a generator in the second has nontrivial cube.
Central shifts add under multiplication, so associativity reduces to triples with
zero central coordinates.

For automorphisms whose square is the identity, conjugation by a group element
reduces the possible generator images to at most twenty pairs across the two models.
-/

public section

namespace Erdos1160

private abbrev Coordinates := Fin 3 × Fin 3 × Fin 3

private def Model (_ : Fin 2) := Coordinates

private instance (a : Fin 2) : Fintype (Model a) := inferInstanceAs (Fintype Coordinates)

private instance (a : Fin 2) : DecidableEq (Model a) := inferInstanceAs (DecidableEq Coordinates)

private def modelOne : Coordinates := (0, 0, 0)

private def modelMul (a : Fin 2) : Coordinates → Coordinates → Coordinates :=
  orderTwentySevenProduct (Fin.castLE (by decide) a) 0

private def modelInv (a : Fin 2) (u : Coordinates) : Coordinates :=
  orderTwentySevenCoordinatePow (Fin.castLE (by decide) a) 0 u 8

private theorem model_one_mul : ∀ (a : Fin 2) (u : Coordinates), modelMul a modelOne u = u := by
  decide +kernel

private theorem model_mul_one : ∀ (a : Fin 2) (u : Coordinates), modelMul a u modelOne = u := by
  decide +kernel

private def shiftCentral (u : Coordinates) (k : ℕ) : Coordinates :=
  (u.1, u.2.1, ⟨((u.2.2 : ℕ) + k) % 3, Nat.mod_lt _ (by decide)⟩)

private theorem model_mul_shiftCentral (a : Fin 2) (u v : Coordinates) (s t : ℕ) :
    modelMul a (shiftCentral u s) (shiftCentral v t) =
      shiftCentral (modelMul a u v) (s + t) := by
  refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
  simp only [modelMul, orderTwentySevenProduct, shiftCentral, Fin.val_mk]
  omega

private theorem shiftCentral_zero (i j k : Fin 3) :
    shiftCentral (i, j, 0) k = (i, j, k) := by
  refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
  simp [shiftCentral]

private theorem model_mul_assoc_zero_central :
    ∀ (a : Fin 2) (i j i' j' i'' j'' : Fin 3),
    modelMul a (modelMul a (i, j, 0) (i', j', 0)) (i'', j'', 0) =
      modelMul a (i, j, 0) (modelMul a (i', j', 0) (i'', j'', 0)) := by
  decide +kernel

private theorem model_mul_assoc (a : Fin 2) (u v w : Coordinates) :
    modelMul a (modelMul a u v) w = modelMul a u (modelMul a v w) := by
  obtain ⟨i, j, k⟩ := u
  obtain ⟨i', j', k'⟩ := v
  obtain ⟨i'', j'', k''⟩ := w
  rw [← shiftCentral_zero i j k, ← shiftCentral_zero i' j' k', ← shiftCentral_zero i'' j'' k'']
  simp only [model_mul_shiftCentral, model_mul_assoc_zero_central, Nat.add_assoc]

private theorem model_inv_mul_cancel : ∀ (a : Fin 2) (u : Coordinates),
    modelMul a (modelInv a u) u = modelOne := by
  decide +kernel

private instance (a : Fin 2) : Group (Model a) where
  one := modelOne
  mul := modelMul a
  inv := modelInv a
  one_mul := model_one_mul a
  mul_one := model_mul_one a
  mul_assoc := model_mul_assoc a
  inv_mul_cancel := model_inv_mul_cancel a

private def modelX (a : Fin 2) : Model a := (1, 0, 0)

private def modelY (a : Fin 2) : Model a := (0, 1, 0)

private theorem model_nonabelian : ∀ a : Fin 2, modelX a * modelY a ≠ modelY a * modelX a := by
  decide +kernel

private theorem model_zero_cube : ∀ u : Model 0, u ^ 3 = 1 := by
  decide +kernel

private theorem model_one_cube : modelX 1 ^ 3 ≠ 1 := by
  decide +kernel

/-- The standard nonabelian model with the indicated cube parameter. -/
def orderTwentySevenModel (a : Fin 2) : FiniteGrp.{0} := FiniteGrp.of (Model a)

/-- Each normalized model has order twenty-seven. -/
theorem orderTwentySevenModel_card (a : Fin 2) : Nat.card (orderTwentySevenModel a) = 27 := by
  change Nat.card (Model a) = 27
  rw [Nat.card_eq_fintype_card]
  rfl

private theorem model_classes_ne : cls (orderTwentySevenModel 0) ≠ cls (orderTwentySevenModel 1) := by
  intro h
  obtain ⟨e⟩ := (cls_eq_iff _ _).mp h
  change Model 0 ≃* Model 1 at e
  have hcube := congrArg e (model_zero_cube (e.symm (modelX 1)))
  rw [map_pow, e.apply_symm_apply, map_one] at hcube
  exact model_one_cube hcube

/-- There are at least two nonabelian group classes of order twenty-seven. -/
theorem two_le_gWith_nonabelian_twenty_seven :
    2 ≤ gWith (fun G => ¬ IsAbelian G) 27 := by
  let f (a : Fin 2) := cls (orderTwentySevenModel a)
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (model_classes_ne h)
    · exact False.elim (model_classes_ne h.symm)
    · rfl
  have hsub : Set.range f ⊆ classesWith (fun G => ¬ IsAbelian G) 27 := by
    rintro _ ⟨a, rfl⟩
    refine ⟨orderTwentySevenModel a, ⟨orderTwentySevenModel_card a, ?_⟩, rfl⟩
    intro h
    exact model_nonabelian a (h (modelX a) (modelY a))
  have hcard := Set.ncard_le_ncard hsub (classesWith_finite (fun G => ¬ IsAbelian G) 27)
  rwa [Set.ncard_range_of_injective hf, Nat.card_fin] at hcard

/-- info: 'Erdos1160.two_le_gWith_nonabelian_twenty_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_le_gWith_nonabelian_twenty_seven

private def modelZ (a : Fin 2) : Model a := (0, 0, 1)

private def modelWord (a : Fin 2) (t : Model a) : Model a :=
  @orderTwentySevenWord (Model a) _ (modelX a) (modelY a) (modelZ a) t

private theorem model_word_eq_components : ∀ (a : Fin 2) (i j k : Fin 3),
    modelWord a (i, j, k) = ((i, j, k) : Model a) := by
  intro a i j k
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem model_word_eq (a : Fin 2) (t : Model a) : modelWord a t = t :=
  model_word_eq_components a (show Coordinates from t).1 (show Coordinates from t).2.1
    (show Coordinates from t).2.2

private theorem model_central : ∀ (a : Fin 2) (u : Model a), modelZ a * u = u * modelZ a := by
  decide +kernel

private theorem model_z_cube : ∀ a : Fin 2, modelZ a ^ 3 = 1 := by
  decide +kernel

private theorem model_x_cube : ∀ a : Fin 2, modelX a ^ 3 = modelZ a ^ (a : ℕ) := by
  decide +kernel

private theorem model_y_cube : ∀ a : Fin 2, modelY a ^ 3 = 1 := by
  decide +kernel

private theorem model_yx : ∀ a : Fin 2, modelY a * modelX a = modelZ a * modelX a * modelY a := by
  decide +kernel

private theorem model_z_ne_one : ∀ a : Fin 2, modelZ a ≠ 1 := by
  decide +kernel

/-- Every nonabelian group of order twenty-seven is isomorphic to a normalized model. -/
theorem exists_orderTwentySevenModel_iso (G : FiniteGrp.{0}) (hG : Nat.card G = 27)
    (hnc : ¬ IsAbelian G) : ∃ a : Fin 2, Nonempty (G ≃* orderTwentySevenModel a) := by
  obtain ⟨a, b, x, y, z, hz, hz3, hx, hy, hxy, hbij⟩ :=
    orderTwentySeven_chart_exists hG (fun h => hnc h.is_comm.comm)
  obtain ⟨c, x', y', z', hz', hz'3, hx', hy', hxy', hbij'⟩ :=
    orderTwentySeven_normalized_chart a b x y z hz hz3 hx hy hxy hbij
  refine ⟨c, ?_⟩
  change Nonempty (G ≃* Model c)
  let d := Fin.castLE (by decide : 2 ≤ 3) c
  have hword : orderTwentySevenWord (modelX c) (modelY c) (modelZ c) = id :=
    funext (model_word_eq c)
  exact orderTwentySeven_mulEquiv_of_chart d 0 x' y' z' (modelX c) (modelY c) (modelZ c)
    hz' hz'3 hx' (by simpa using hy') hxy' hbij' (model_central c) (model_z_cube c)
    (model_x_cube c) (by simpa using model_y_cube c) (model_yx c) (hword ▸ Function.bijective_id)

private def imageOfZ (a : Fin 2) (u v : Model a) : Model a := v * u * v⁻¹ * u⁻¹

private def actionWord (a : Fin 2) (u v t : Model a) : Model a :=
  orderTwentySevenWord u v (imageOfZ a u v) t

private theorem model_automorphism_z (a : Fin 2) (α : MulAut (Model a)) :
    α (modelZ a) = imageOfZ a (α (modelX a)) (α (modelY a)) := by
  have hxy := congrArg α (model_yx a)
  simp only [map_mul] at hxy
  rw [imageOfZ, hxy, mul_inv_cancel_right, mul_inv_cancel_right]

private theorem model_automorphism_word (a : Fin 2) (α : MulAut (Model a)) (t : Model a) :
    α t = actionWord a (α (modelX a)) (α (modelY a)) t := by
  calc
    α t = α (orderTwentySevenWord (modelX a) (modelY a) (modelZ a) t) :=
      congrArg α (model_word_eq a t).symm
    _ = actionWord a (α (modelX a)) (α (modelY a)) t := by
      simp only [actionWord, orderTwentySevenWord, map_mul, map_pow, model_automorphism_z a α]

private def eligibleImages (a : Fin 2) (u v : Model a) : Bool :=
  let z := imageOfZ a u v
  decide (z ≠ 1 ∧ u ^ 3 = z ^ (a : ℕ) ∧ v ^ 3 = 1 ∧
    actionWord a u v u = modelX a ∧ actionWord a u v v = modelY a)

private def normalizedImages (a : Fin 2) (u v : Model a) : Bool :=
  let z : Coordinates := imageOfZ a u v
  let x : Coordinates := u
  let y : Coordinates := v
  if x.1 = z.2.2 ∧ x.2.1 = 0 then decide (y.2.2 = 0) else decide (x.2.2 = 0)

private def conjugatedWord (a : Fin 2) (u v w : Model a) (t : Model a) : Model a :=
  w * actionWord a u v (w⁻¹ * t * w) * w⁻¹

private theorem eligible_normalizes :
    ∀ (a : Fin 2) (u v : Model a), eligibleImages a u v → ∃ r s : Fin 3,
      normalizedImages a (conjugatedWord a u v (r, s, 0) (modelX a))
        (conjugatedWord a u v (r, s, 0) (modelY a)) := by
  decide +kernel

/-- Record the two generator images of an automorphism in normalized coordinates. -/
noncomputable def orderTwentySevenInvolutionImages (a : Fin 2) (α : MulAut (orderTwentySevenModel a)) :
    (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) :=
  let f : MulAut (Model a) := α
  (f (modelX a), f (modelY a))

/-- The two generator images determine the entire automorphism. -/
theorem orderTwentySevenInvolutionImages_injective (a : Fin 2) :
    Function.Injective (orderTwentySevenInvolutionImages a) := by
  intro α β h
  let α' : MulAut (Model a) := α
  let β' : MulAut (Model a) := β
  have h' : (α' (modelX a), α' (modelY a)) = (β' (modelX a), β' (modelY a)) := h
  have eq : α' = β' := by
    ext t
    calc
      α' t = actionWord a (α' (modelX a)) (α' (modelY a)) t := model_automorphism_word a α' t
      _ = actionWord a (β' (modelX a)) (β' (modelY a)) t :=
        congrArg (fun uv : Model a × Model a => actionWord a uv.1 uv.2 t) h'
      _ = β' t := (model_automorphism_word a β' t).symm
  exact eq

/-- The candidate keys for involutions after normalization by inner automorphisms. -/
def orderTwentySevenInvolutionKeys :
    Finset (Fin 2 × ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3))) :=
  Finset.univ.filter fun k => eligibleImages k.1 k.2.1 k.2.2 && normalizedImages k.1 k.2.1 k.2.2

/-- The candidate keys for the two models number at most twenty in total. -/
theorem orderTwentySevenInvolutionKeys_card_le : orderTwentySevenInvolutionKeys.card ≤ 20 := by
  decide +kernel

private theorem automorphism_eligible (a : Fin 2) (α : MulAut (Model a)) (hα : ∀ t, α (α t) = t) :
    eligibleImages a (α (modelX a)) (α (modelY a)) := by
  have hz := model_automorphism_z a α
  unfold eligibleImages
  rw [decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hz]
    intro h
    exact model_z_ne_one a (α.injective (h.trans (map_one α).symm))
  · rw [← hz, ← map_pow, ← map_pow, model_x_cube]
  · rw [← map_pow, model_y_cube, map_one]
  · exact (model_automorphism_word a α _).symm.trans (hα _)
  · exact (model_automorphism_word a α _).symm.trans (hα _)

/-- Every involution has a candidate key after conjugation by an inner automorphism. -/
theorem exists_orderTwentySevenInvolutionImages_mem (a : Fin 2)
    (α : MulAut (orderTwentySevenModel a)) (hα : ∀ t, α (α t) = t) :
    ∃ e β : MulAut (orderTwentySevenModel a), (∀ t, e (α t) = β (e t)) ∧
      (a, orderTwentySevenInvolutionImages a β) ∈ orderTwentySevenInvolutionKeys := by
  change MulAut (Model a) at α
  change ∀ t : Model a, α (α t) = t at hα
  obtain ⟨r, s, hrs⟩ := eligible_normalizes a _ _ (automorphism_eligible a α hα)
  let w : Model a := (r, s, 0)
  let e := MulAut.conj w
  let β := e.symm.trans (α.trans e)
  have hβ (t : Model a) : β (β t) = t := by
    simp only [β, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hα, MulEquiv.apply_symm_apply]
  have hconj (t : Model a) :
      β t = conjugatedWord a (α (modelX a)) (α (modelY a)) w t := by
    simp only [β, e, MulEquiv.trans_apply, MulAut.conj_apply, MulAut.conj_symm_apply,
      conjugatedWord]
    rw [model_automorphism_word a α (w⁻¹ * t * w)]
  refine ⟨e, β, ?_, ?_⟩
  · intro t
    change Model a at t
    change e (α t) = β (e t)
    simp only [β, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  · rw [orderTwentySevenInvolutionKeys, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change (eligibleImages a (β (modelX a)) (β (modelY a)) &&
      normalizedImages a (β (modelX a)) (β (modelY a))) = true
    rw [Bool.and_eq_true]
    refine ⟨automorphism_eligible a β hβ, ?_⟩
    rw [hconj (modelX a), hconj (modelY a)]
    exact hrs

/-- info: 'Erdos1160.exists_orderTwentySevenInvolutionImages_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_orderTwentySevenInvolutionImages_mem

end Erdos1160
