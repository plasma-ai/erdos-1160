module

public import Erdos1160.BinaryAlternatingBasis
public import Erdos1160.HigmanCount

/-!
# Nine Higman classes with a six-dimensional quotient

The quadratic zero count and the size of the polar radical distinguish nine
forms with a one-dimensional square subgroup.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

private abbrev V := Fin 6 → ZMod 2
private abbrev W := Fin 1 → ZMod 2
private abbrev Family := Idx 6 → W

private def pairCount (i : Fin 9) : ℕ :=
  (#[0, 1, 1, 1, 2, 2, 2, 3, 3] : Array ℕ)[i.val]!

private def squareBits (i : Fin 9) : ℕ :=
  (#[1, 0, 3, 4, 0, 3, 16, 0, 3] : Array ℕ)[i.val]!

private def model (i : Fin 9) (p : Idx 6) : W :=
  fun _ => if p.val.1 = p.val.2 then
    if (squareBits i).testBit p.val.1.val then 1 else 0
  else binaryAlternatingEntry (pairCount i) p.val.1.val p.val.2.val

private theorem model_spans (i : Fin 9) : Spans (model i) := by
  have hn : ∀ j : Fin 9, ∃ p : Idx 6, model j p = fun _ => 1 := by decide +kernel
  obtain ⟨p, hp⟩ := hn i
  have hw : ∀ w : W, w = 0 ∨ w = (fun _ => 1) := by decide +kernel
  change Submodule.span (ZMod 2) (Set.range (model i)) = ⊤
  apply top_unique
  intro w _
  rcases hw w with rfl | rfl
  · exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨p, hp⟩

private def polarMap (b : Family) (v : V) : V →ₗ[ZMod 2] W where
  toFun w := beta b v w + beta b w v
  map_add' w u := by
    change beta b v (w + u) + beta b (w + u) v =
      beta b v w + beta b w v + (beta b v u + beta b u v)
    rw [beta_add_left, beta_add_right]
    abel
  map_smul' c w := by
    change beta b v (c • w) + beta b (c • w) v = c • (beta b v w + beta b w v)
    rcases zmod_two_cases c with rfl | rfl
    · simp [beta_zero_left, beta_zero_right]
    · simp

private def radicalCode (b : Family) (v : V) : Prop :=
  ∀ j : Fin 6, beta b v (Pi.single j 1) + beta b (Pi.single j 1) v = 0

private instance (b : Family) (v : V) : Decidable (radicalCode b v) := by
  unfold radicalCode
  infer_instance

private theorem radicalCode_iff (b : Family) (v : V) :
    radicalCode b v ↔ ∀ w : V, quad b (v + w) = quad b v + quad b w := by
  have hpolar (w : V) :
      quad b (v + w) = quad b v + quad b w ↔ polarMap b v w = 0 := by
    rw [quad_add, add_assoc (quad b v + quad b w)]
    change _ ↔ beta b v w + beta b w v = 0
    constructor
    · intro h
      exact add_left_cancel (h.trans (add_zero _).symm)
    · intro h
      rw [h, add_zero]
  constructor
  · intro h w
    apply (hpolar w).mpr
    have he : polarMap b v = 0 := by
      apply (Pi.basisFun (ZMod 2) (Fin 6)).ext
      intro j
      rw [Pi.basisFun_apply, LinearMap.zero_apply]
      change beta b v (Pi.single j 1) + beta b (Pi.single j 1) v = 0
      exact h j
    rw [he, LinearMap.zero_apply]
  · intro h j
    exact (hpolar (Pi.single j 1)).mp (h (Pi.single j 1))

private noncomputable def countSignature (b : Family) : ℕ × ℕ :=
  (Nat.card {v : V // quad b v = 0}, Nat.card {v : V // radicalCode b v})

private theorem countSignature_eq_of_mulEquiv {b c : Family} (hb : Spans b) (hc : Spans c)
    (e : HG b ≃* HG c) : countSignature b = countSignature c := by
  obtain ⟨A, B, h⟩ := exists_aut_of_mulEquiv b hb hc e
  apply Prod.ext
  · apply Nat.card_congr (A.toEquiv.subtypeEquiv ?_)
    intro v
    change quad b v = 0 ↔ quad c (A v) = 0
    calc
      quad b v = 0 ↔ B (quad b v) = B 0 := B.injective.eq_iff.symm
      _ ↔ _ := by rw [h v, B.map_zero]
  · apply Nat.card_congr (A.toEquiv.subtypeEquiv ?_)
    intro v
    rw [radicalCode_iff, radicalCode_iff]
    constructor
    · intro hv w
      change quad c (A v + w) = quad c (A v) + quad c w
      obtain ⟨u, rfl⟩ := A.surjective w
      have he := h (v + u)
      rw [A.map_add] at he
      rw [← he, hv u, B.map_add, h v, h u]
    · intro hv w
      change quad b (v + w) = quad b v + quad b w
      apply B.injective
      rw [B.map_add, h (v + w), A.map_add, h v, h w]
      exact hv (A w)

private def modelSignature (i : Fin 9) : ℕ × ℕ :=
  (#[ (32, 64), (48, 16), (16, 16), (32, 16), (40, 4),
      (24, 4), (32, 4), (36, 1), (28, 1)] : Array (ℕ × ℕ))[i.val]!

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countSignature_model (i : Fin 9) : countSignature (model i) = modelSignature i := by
  apply Prod.ext
  · change Nat.card {v : V // quad (model i) v = 0} = (modelSignature i).1
    rw [Nat.card_eq_fintype_card]
    revert i
    decide +kernel
  · change Nat.card {v : V // radicalCode (model i) v} = (modelSignature i).2
    rw [Nat.card_eq_fintype_card]
    revert i
    decide +kernel

private theorem modelSignature_injective : Function.Injective modelSignature := by
  decide +kernel

open Classical in
private theorem model_mem_spanning (i : Fin 9) : model i ∈ spanning 6 1 := by
  simp only [spanning, mem_filter, mem_univ, true_and]
  exact model_spans i

open Classical in
/-- At least nine isomorphism classes have Higman coordinate dimensions six and one. -/
theorem nine_le_spanning_classes_six_one :
    9 ≤ ((spanning 6 1).image (hclass 6 1)).card := by
  let f (i : Fin 9) := hclass 6 1 (model i)
  have hf : Function.Injective f := by
    intro i j hij
    obtain ⟨e⟩ := (cls_eq_iff _ _).mp hij
    apply modelSignature_injective
    rw [← countSignature_model, ← countSignature_model]
    exact countSignature_eq_of_mulEquiv (model_spans i) (model_spans j) e
  have hsub : univ.image f ⊆ (spanning 6 1).image (hclass 6 1) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨model i, model_mem_spanning i, rfl⟩
  have h := card_le_card hsub
  rwa [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.nine_le_spanning_classes_six_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.nine_le_spanning_classes_six_one
