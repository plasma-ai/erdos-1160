module

public import Erdos1160.HigmanDualInvariantLower
public import Mathlib.Data.Fintype.Sum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

section SquareZero

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem finrank_map_mkQ_add [Module.Finite (ZMod 2) V] (P Q : Submodule (ZMod 2) V) (hPQ : P ≤ Q) :
    Module.finrank (ZMod 2) (Q.map P.mkQ) + Module.finrank (ZMod 2) P =
      Module.finrank (ZMod 2) Q := by
  have h := (P.mkQ.domRestrict Q).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe hPQ).finrank_eq] at h
  exact h

private def dimSubspaceBelowEquiv (E : Submodule (ZMod 2) V) (m : ℕ) :
    DimSubspace E m ≃ {S : DimSubspace V m // S.val ≤ E} where
  toFun S := ⟨⟨S.val.map E.subtype,
    (Submodule.finrank_map_subtype_eq _ _).trans S.property⟩, Submodule.map_subtype_le _ _⟩
  invFun S := ⟨S.val.val.comap E.subtype,
    (Submodule.comapSubtypeEquivOfLe S.property).finrank_eq.trans S.val.property⟩
  left_inv S := Subtype.ext (Submodule.comap_map_eq_of_injective Subtype.coe_injective _)
  right_inv S := Subtype.ext (Subtype.ext (by
    change (S.val.val.comap E.subtype).map E.subtype = S.val.val
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr S.property]))

private theorem card_dimSubspace_not_below [Module.Finite (ZMod 2) V] [Finite V] (E : Submodule (ZMod 2) V) (m : ℕ) :
    Nat.card {S : DimSubspace V m // ¬ S.val ≤ E} =
      gaussCard (Module.finrank (ZMod 2) V) m - gaussCard (Module.finrank (ZMod 2) E) m := by
  classical
  let : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun S : Submodule (ZMod 2) V => (S : Set V)) SetLike.coe_injective
  have h := Nat.card_congr (Equiv.sumCompl (fun S : DimSubspace V m => S.val ≤ E))
  rw [Nat.card_sum, ← Nat.card_congr (dimSubspaceBelowEquiv E m),
    card_dimSubspace_eq_gaussCard, card_dimSubspace_eq_gaussCard] at h
  omega

private theorem squareZeroBase_image_eq_bot (T : V →ₗ[ZMod 2] V) (m : ℕ)
    (S : DimSubspace T.ker m) : ((kernelSubspaceInvariantEmbedding T m S).val).map T = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨x, hx, rfl⟩
  rw [LinearMap.mem_ker.mp (Submodule.map_subtype_le T.ker S.val hx)]
  exact Submodule.zero_mem _

section Line

variable (T : V →ₗ[ZMod 2] V) (hT : T.range ≤ T.ker) (L : DimSubspace T.range 1)

private abbrev imageLine : Submodule (ZMod 2) V := L.val.map T.range.subtype

include hT in
private theorem imageLine_le_ker : imageLine T L ≤ T.ker :=
  (Submodule.map_subtype_le _ _).trans hT

private theorem imageLine_finrank : Module.finrank (ZMod 2) (imageLine T L) = 1 :=
  (Submodule.finrank_map_subtype_eq _ _).trans L.property

include hT in
private theorem imageLine_invariant : imageLine T L ≤ (imageLine T L).comap T := by
  intro x hx
  change T x ∈ imageLine T L
  rw [LinearMap.mem_ker.mp (imageLine_le_ker T hT L hx)]
  exact Submodule.zero_mem _

private abbrev quotientMap := (imageLine T L).mapQ (imageLine T L) T (imageLine_invariant T hT L)

private theorem ker_quotientMap_finrank [Module.Finite (ZMod 2) V] : Module.finrank (ZMod 2) (quotientMap T hT L).ker =
    Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range :=
  finrank_ker_mapQ_self T _ (Submodule.map_subtype_le _ _) (imageLine_invariant T hT L)

private theorem mappedKer_le_ker_quotientMap :
    T.ker.map (imageLine T L).mkQ ≤ (quotientMap T hT L).ker := by
  rw [Submodule.ker_mapQ]
  apply Submodule.map_mono
  intro x hx
  change T x ∈ imageLine T L
  rw [LinearMap.mem_ker.mp hx]
  exact Submodule.zero_mem _

private abbrev fixedPart : Submodule (ZMod 2) (quotientMap T hT L).ker :=
  (T.ker.map (imageLine T L).mkQ).comap (quotientMap T hT L).ker.subtype

private theorem fixedPart_finrank [Module.Finite (ZMod 2) V] : Module.finrank (ZMod 2) (fixedPart T hT L) =
    Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range - 1 := by
  rw [(Submodule.comapSubtypeEquivOfLe (mappedKer_le_ker_quotientMap T hT L)).finrank_eq]
  have hd := finrank_map_mkQ_add (imageLine T L) T.ker (imageLine_le_ker T hT L)
  rw [imageLine_finrank T L] at hd
  have ht := T.finrank_range_add_finrank_ker
  omega

private abbrev MixedSpace (m : ℕ) := {S : DimSubspace (quotientMap T hT L).ker m //
  ¬ S.val ≤ fixedPart T hT L}

private theorem card_mixedSpace [Module.Finite (ZMod 2) V] [Finite V] (m : ℕ) :
    Nat.card (MixedSpace T hT L m) =
      gaussCard (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range) m -
      gaussCard (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range - 1) m := by
  let : Finite (V ⧸ imageLine T L) :=
    Finite.of_surjective (imageLine T L).mkQ (imageLine T L).mkQ_surjective
  rw [card_dimSubspace_not_below, ker_quotientMap_finrank, fixedPart_finrank]

private abbrev ambientLift {m : ℕ} (S : MixedSpace T hT L m) : Submodule (ZMod 2) V :=
  (S.val.val.map (quotientMap T hT L).ker.subtype).comap (imageLine T L).mkQ

private theorem imageLine_le_ambientLift {m : ℕ} (S : MixedSpace T hT L m) :
    imageLine T L ≤ ambientLift T hT L S :=
  (imageLine T L).le_comap_mkQ _

private theorem ambientLift_map_mkQ {m : ℕ} (S : MixedSpace T hT L m) :
    (ambientLift T hT L S).map (imageLine T L).mkQ =
      S.val.val.map (quotientMap T hT L).ker.subtype :=
  Submodule.map_comap_eq_of_surjective (imageLine T L).mkQ_surjective _

private theorem ambientLift_finrank [Module.Finite (ZMod 2) V] {m : ℕ} (S : MixedSpace T hT L m) :
    Module.finrank (ZMod 2) (ambientLift T hT L S) = m + 1 := by
  have h := finrank_map_mkQ_add _ _ (imageLine_le_ambientLift T hT L S)
  rw [ambientLift_map_mkQ, Submodule.finrank_map_subtype_eq, S.val.property, imageLine_finrank] at h
  exact h.symm

private theorem ambientLift_image_le_line {m : ℕ} (S : MixedSpace T hT L m) :
    (ambientLift T hT L S).map T ≤ imageLine T L := by
  rintro _ ⟨x, hx, rfl⟩
  have hq : (imageLine T L).mkQ x ∈ (quotientMap T hT L).ker :=
    Submodule.map_subtype_le _ _ hx
  have hz := LinearMap.mem_ker.mp hq
  change (imageLine T L).mkQ (T x) = 0 at hz
  simpa only [← LinearMap.mem_ker, Submodule.ker_mkQ] using hz

private theorem ambientLift_not_le_ker {m : ℕ} (S : MixedSpace T hT L m) :
    ¬ ambientLift T hT L S ≤ T.ker := by
  intro h
  have hmap := Submodule.map_mono (f := (imageLine T L).mkQ) h
  rw [ambientLift_map_mkQ] at hmap
  exact S.property (Submodule.map_le_iff_le_comap.mp hmap)

private theorem ambientLift_image_eq_line [Module.Finite (ZMod 2) V] {m : ℕ} (S : MixedSpace T hT L m) :
    (ambientLift T hT L S).map T = imageLine T L := by
  apply Submodule.eq_of_le_of_finrank_le (ambientLift_image_le_line T hT L S)
  rw [imageLine_finrank]
  apply Nat.pos_of_ne_zero
  intro h
  have hb := Submodule.finrank_eq_zero.mp h
  apply ambientLift_not_le_ker T hT L S
  intro x hx
  have hm : T x ∈ (ambientLift T hT L S).map T := ⟨x, hx, rfl⟩
  rw [hb, Submodule.mem_bot] at hm
  exact hm

private def liftMixedSpace [Module.Finite (ZMod 2) V] {m : ℕ} (S : MixedSpace T hT L m) : InvariantSubspace T (m + 1) :=
  ⟨ambientLift T hT L S, ambientLift_finrank T hT L S,
    (ambientLift_image_le_line T hT L S).trans (imageLine_le_ambientLift T hT L S)⟩

private theorem liftMixedSpace_injective [Module.Finite (ZMod 2) V] (m : ℕ) :
    Function.Injective (liftMixedSpace T hT L (m := m)) := by
  intro S S' h
  apply Subtype.ext
  apply Subtype.ext
  apply Submodule.map_injective_of_injective (quotientMap T hT L).ker.subtype_injective
  rw [← ambientLift_map_mkQ, ← ambientLift_map_mkQ]
  exact congrArg (fun U : InvariantSubspace T (m + 1) => U.val.map (imageLine T L).mkQ) h

end Line

/-- A square-zero endomorphism preserves its kernel subspaces, and every line
in its image gives a disjoint family with that exact image. -/
theorem card_squareZero_invariant_succ_lower [Module.Finite (ZMod 2) V] [Finite V]
    (T : V →ₗ[ZMod 2] V) (hT : T.range ≤ T.ker) (m : ℕ) :
    let f := Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range
    gaussCard f (m + 1) + gaussCard (Module.finrank (ZMod 2) T.range) 1 *
      (gaussCard f m - gaussCard (f - 1) m) ≤ Nat.card (InvariantSubspace T (m + 1)) := by
  classical
  let X := DimSubspace T.range 1
  let B (L : X) := MixedSpace T hT L m
  let Y := InvariantSubspace T (m + 1)
  let f : DimSubspace T.ker (m + 1) ⊕ (Σ L : X, B L) → Y :=
    Sum.elim (kernelSubspaceInvariantEmbedding T (m + 1)) fun p => liftMixedSpace T hT p.1 p.2
  have hf : Function.Injective f := by
    intro x y h
    rcases x with S | ⟨L, S⟩ <;> rcases y with S' | ⟨L', S'⟩
    · exact congrArg Sum.inl ((kernelSubspaceInvariantEmbedding T (m + 1)).injective h)
    · have he := congrArg (fun U : Y => U.val.map T) h
      change ((kernelSubspaceInvariantEmbedding T (m + 1) S).val).map T =
        (ambientLift T hT L' S').map T at he
      rw [squareZeroBase_image_eq_bot, ambientLift_image_eq_line] at he
      have hd := imageLine_finrank T L'
      rw [← he, finrank_bot] at hd
      omega
    · have he := congrArg (fun U : Y => U.val.map T) h.symm
      change ((kernelSubspaceInvariantEmbedding T (m + 1) S').val).map T =
        (ambientLift T hT L S).map T at he
      rw [squareZeroBase_image_eq_bot, ambientLift_image_eq_line] at he
      have hd := imageLine_finrank T L
      rw [← he, finrank_bot] at hd
      omega
    · have he := congrArg (fun U : Y => U.val.map T) h
      change (ambientLift T hT L S).map T = (ambientLift T hT L' S').map T at he
      rw [ambientLift_image_eq_line, ambientLift_image_eq_line] at he
      have hl : L = L' := Subtype.ext (Submodule.map_injective_of_injective T.range.subtype_injective he)
      subst L'
      exact congrArg (fun S : B L => Sum.inr (Sigma.mk L S) :
        B L → DimSubspace T.ker (m + 1) ⊕ (Σ L : X, B L)) (liftMixedSpace_injective T hT L m h)
  let : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun U : Submodule (ZMod 2) V => (U : Set V)) SetLike.coe_injective
  let : Finite (Submodule (ZMod 2) T.ker) :=
    Finite.of_injective (fun U : Submodule (ZMod 2) T.ker => (U : Set T.ker)) SetLike.coe_injective
  let : Finite (Submodule (ZMod 2) T.range) :=
    Finite.of_injective (fun U : Submodule (ZMod 2) T.range => (U : Set T.range)) SetLike.coe_injective
  let : ∀ L : X, Finite (B L) := fun L => by
    let : Finite (V ⧸ imageLine T L) :=
      Finite.of_surjective (imageLine T L).mkQ (imageLine T L).mkQ_surjective
    let : Finite (Submodule (ZMod 2) (quotientMap T hT L).ker) :=
      Finite.of_injective (fun U : Submodule (ZMod 2) (quotientMap T hT L).ker =>
        (U : Set (quotientMap T hT L).ker)) SetLike.coe_injective
    dsimp only [B, MixedSpace, DimSubspace]
    infer_instance
  let : Fintype X := Fintype.ofFinite X
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_sigma, card_dimSubspace_eq_gaussCard] at h
  have hdim : Module.finrank (ZMod 2) T.ker =
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range := by
    have := T.finrank_range_add_finrank_ker
    omega
  rw [hdim] at h
  simp only [B, card_mixedSpace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at h
  change _ + Nat.card (DimSubspace T.range 1) * _ ≤ _ at h
  rwa [card_dimSubspace_eq_gaussCard] at h

/-- The kernel and image-line families give the lower bound in dimension three. -/
theorem card_squareZero_invariantThree_lower [Module.Finite (ZMod 2) V] [Finite V]
    (T : V →ₗ[ZMod 2] V) (hT : T.range ≤ T.ker) :
    let f := Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range
    gaussCard f 3 + gaussCard (Module.finrank (ZMod 2) T.range) 1 *
      (gaussCard f 2 - gaussCard (f - 1) 2) ≤ Nat.card (InvariantSubspace T 3) :=
  card_squareZero_invariant_succ_lower T hT 2

end SquareZero

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_squareZero_invariantThree_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_squareZero_invariantThree_lower
