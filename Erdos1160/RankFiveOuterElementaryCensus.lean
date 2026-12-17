module

public import Erdos1160.RankFiveOuterImageCount
public import Erdos1160.BinaryCoordinates
public import Erdos1160.HigmanLinearAutOrder

import Erdos1160.HigmanWord
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open scoped BigOperators

/-- The nonidentity elements of order two. -/
abbrev NonidentityInvolutions (G : Type*) [Group G] :=
  {x : G // x ^ 2 = 1 ∧ x ≠ 1}

/-- Ordered independent commuting pairs of involutions. -/
abbrev IndependentInvolutionPairs (G : Type*) [Group G] :=
  {p : G × G //
    p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1 ∧ Commute p.1 p.2 ∧ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2}

/-- Ordered independent commuting triples of involutions. -/
abbrev IndependentInvolutionTriples (G : Type*) [Group G] :=
  {p : G × G × G //
    p.1 ^ 2 = 1 ∧ p.2.1 ^ 2 = 1 ∧ p.2.2 ^ 2 = 1 ∧
      Commute p.1 p.2.1 ∧ Commute p.1 p.2.2 ∧ Commute p.2.1 p.2.2 ∧
      p.1 ≠ 1 ∧ p.2.1 ≠ 1 ∧ p.1 ≠ p.2.1 ∧
      p.2.2 ≠ 1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1 ∧ p.2.2 ≠ p.1 * p.2.1}

/-- The elementary abelian subgroups of order at most eight. -/
abbrev SmallElementarySubgroups (G : Type*) [Group G] :=
  {H : Subgroup G // (∀ x : H, x ^ 2 = 1) ∧ Nat.card H ≤ 8}

private abbrev ElementarySubgroupsAtRank (G : Type*) [Group G] (r : ℕ) :=
  {H : Subgroup G // (∀ x : H, x ^ 2 = 1) ∧ Nat.card H = 2 ^ r}

private abbrev BinaryModel (r : ℕ) := Multiplicative (Fin r → ZMod 2)

private abbrev BinaryEmbeddings (G : Type*) [Group G] (r : ℕ) :=
  {f : BinaryModel r →* G // Function.Injective f}

private theorem card_binaryModel (r : ℕ) : Nat.card (BinaryModel r) = 2 ^ r := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

private theorem exists_binaryModel_of_card {G : Type*} [Group G] [Finite G] (r : ℕ)
    (hsq : ∀ x : G, x ^ 2 = 1) (hc : Nat.card G = 2 ^ r) :
    Nonempty (G ≃* BinaryModel r) := by
  obtain ⟨s, ⟨q⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq
  have h := Nat.card_congr q.toEquiv
  rw [hc, card_binaryModel] at h
  have hrs : r = s := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) h
  subst s
  exact ⟨q⟩

private theorem card_elementarySubgroups_mul_glCard_le {G : Type*} [Group G] [Finite G]
    (r : ℕ) :
    Nat.card (ElementarySubgroupsAtRank G r) * Higman.glCard r ≤ Nat.card (BinaryEmbeddings G r) := by
  classical
  let S := ElementarySubgroupsAtRank G r
  let A := AddAut (Fin r → ZMod 2)
  let q (H : S) : H.val ≃* BinaryModel r :=
    (exists_binaryModel_of_card r H.property.1 H.property.2).some
  let encode (p : S × A) : BinaryEmbeddings G r :=
    ⟨p.1.val.subtype.comp ((q p.1).symm.toMonoidHom.comp
      (AddEquiv.toMultiplicative p.2).toMonoidHom),
      Subtype.val_injective.comp ((q p.1).symm.injective.comp
        (AddEquiv.toMultiplicative p.2).injective)⟩
  have hrange (p : S × A) : (encode p).val.range = p.1.val := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ((q p.1).symm (AddEquiv.toMultiplicative p.2 x)).property
    · intro x hx
      refine ⟨(AddEquiv.toMultiplicative p.2).symm (q p.1 ⟨x, hx⟩), ?_⟩
      change (((q p.1).symm (AddEquiv.toMultiplicative p.2
        ((AddEquiv.toMultiplicative p.2).symm (q p.1 ⟨x, hx⟩)))) : G) = x
      rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  have hinj : Function.Injective encode := by
    rintro ⟨H, a⟩ ⟨K, b⟩ h
    have hh : H = K := by
      apply Subtype.ext
      have hr := congrArg (fun e : BinaryEmbeddings G r => e.val.range) h
      rwa [hrange (H, a), hrange (K, b)] at hr
    subst K
    apply Prod.ext (rfl : H = H)
    apply AddEquiv.ext
    intro x
    have hx := congrArg (fun e : BinaryEmbeddings G r => e.val (Multiplicative.ofAdd x)) h
    change ((((q H).symm (Multiplicative.ofAdd (a x))) : H.val) : G) =
      ((((q H).symm (Multiplicative.ofAdd (b x))) : H.val) : G) at hx
    exact Multiplicative.ofAdd.injective ((q H).symm.injective (Subtype.val_injective hx))
  let : Finite (BinaryModel r →* G) :=
    Finite.of_injective (fun f : BinaryModel r →* G => (f : BinaryModel r → G))
      DFunLike.coe_injective
  have h := Nat.card_le_card_of_injective encode hinj
  rwa [Nat.card_prod, Higman.card_addAut_eq_glCard] at h

private def binaryBasisElement {r : ℕ} (i : Fin r) : BinaryModel r :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem binaryModel_square {r : ℕ} (x : BinaryModel r) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd x) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem binaryBasisElement_ne_one {r : ℕ} (i : Fin r) :
    binaryBasisElement i ≠ 1 := by
  intro h
  have hi := congrArg (fun x : BinaryModel r => x.toAdd i) h
  change (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2) i = 0 at hi
  rw [Pi.single_eq_same] at hi
  exact one_ne_zero hi

private theorem binaryBasisElement_ne {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    binaryBasisElement i ≠ binaryBasisElement j := by
  intro h
  have hi := congrArg (fun x : BinaryModel r => x.toAdd i) h
  change (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2) i =
    (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) i at hi
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
  exact one_ne_zero hi

private theorem binaryBasisElement_two_ne_mul :
    binaryBasisElement (2 : Fin 3) ≠ binaryBasisElement (0 : Fin 3) * binaryBasisElement 1 := by
  intro h
  have hx := congrArg (fun x : BinaryModel 3 => x.toAdd 2) h
  change (Pi.single (2 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2) 2 =
    (Pi.single (0 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2) 2 +
      (Pi.single (1 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2) 2 at hx
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero] at hx
  exact one_ne_zero hx

private theorem map_bitWord_to_group {G K : Type*} [Group G] [Group K]
    (f : G →* K) {r : ℕ} (a : Fin r → G) (w : Fin r → ZMod 2) :
    f (Higman.bitWord a w) = Higman.bitWord (f ∘ a) w := by
  induction r with
  | zero => simp [Higman.bitWord]
  | succ r ih =>
    simp only [Higman.bitWord, map_mul, map_pow, ih, Function.comp_apply]
    rfl

private theorem binaryEmbeddings_basis_injective {G : Type*} [Group G] (r : ℕ) :
    Function.Injective (fun f : BinaryEmbeddings G r => fun i : Fin r => f.val (binaryBasisElement i)) := by
  intro f g h
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have hword : Higman.bitWord (binaryBasisElement (r := r)) x.toAdd = x :=
    Higman.map_bitWord_coordinates (MonoidHom.id (BinaryModel r)) _ (fun _ => rfl) x.toAdd
  have hb : f.val ∘ binaryBasisElement = g.val ∘ binaryBasisElement := h
  rw [← hword, map_bitWord_to_group f.val, map_bitWord_to_group g.val, hb]

private theorem binaryEmbeddings_value_square {G : Type*} [Group G] {r : ℕ}
    (f : BinaryEmbeddings G r) (i : Fin r) : f.val (binaryBasisElement i) ^ 2 = 1 := by
  rw [← map_pow, binaryModel_square, map_one]

private theorem binaryEmbeddings_value_commute {G : Type*} [Group G] {r : ℕ}
    (f : BinaryEmbeddings G r) (i j : Fin r) :
    Commute (f.val (binaryBasisElement i)) (f.val (binaryBasisElement j)) :=
  (show Commute (binaryBasisElement i) (binaryBasisElement j) from mul_comm _ _).map f.val

private theorem binaryEmbeddings_value_ne_one {G : Type*} [Group G] {r : ℕ}
    (f : BinaryEmbeddings G r) (i : Fin r) : f.val (binaryBasisElement i) ≠ 1 := by
  intro h
  apply binaryBasisElement_ne_one i
  apply f.property
  simpa only [map_one] using h

private theorem binaryEmbeddings_value_ne {G : Type*} [Group G] {r : ℕ}
    (f : BinaryEmbeddings G r) {i j : Fin r} (hij : i ≠ j) :
    f.val (binaryBasisElement i) ≠ f.val (binaryBasisElement j) :=
  fun h => binaryBasisElement_ne hij (f.property h)

private theorem card_binaryEmbeddings_one_le {G : Type*} [Group G] [Finite G] :
    Nat.card (BinaryEmbeddings G 1) ≤ Nat.card (NonidentityInvolutions G) := by
  let e (f : BinaryEmbeddings G 1) : NonidentityInvolutions G :=
    ⟨f.val (binaryBasisElement 0), binaryEmbeddings_value_square f 0,
      binaryEmbeddings_value_ne_one f 0⟩
  apply Nat.card_le_card_of_injective e
  intro f g h
  apply binaryEmbeddings_basis_injective 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  exact congrArg Subtype.val h

private theorem card_binaryEmbeddings_two_le {G : Type*} [Group G] [Finite G] :
    Nat.card (BinaryEmbeddings G 2) ≤ Nat.card (IndependentInvolutionPairs G) := by
  let e (f : BinaryEmbeddings G 2) : IndependentInvolutionPairs G :=
    ⟨(f.val (binaryBasisElement 0), f.val (binaryBasisElement 1)),
      binaryEmbeddings_value_square f 0, binaryEmbeddings_value_square f 1,
      binaryEmbeddings_value_commute f 0 1, binaryEmbeddings_value_ne_one f 0,
      binaryEmbeddings_value_ne_one f 1, binaryEmbeddings_value_ne f (by decide)⟩
  apply Nat.card_le_card_of_injective e
  intro f g h
  apply binaryEmbeddings_basis_injective 2
  funext i
  fin_cases i
  · exact congrArg (fun p : IndependentInvolutionPairs G => p.val.1) h
  · exact congrArg (fun p : IndependentInvolutionPairs G => p.val.2) h

private theorem card_binaryEmbeddings_three_le {G : Type*} [Group G] [Finite G] :
    Nat.card (BinaryEmbeddings G 3) ≤ Nat.card (IndependentInvolutionTriples G) := by
  let e (f : BinaryEmbeddings G 3) : IndependentInvolutionTriples G :=
    ⟨(f.val (binaryBasisElement 0), f.val (binaryBasisElement 1), f.val (binaryBasisElement 2)),
      binaryEmbeddings_value_square f 0, binaryEmbeddings_value_square f 1,
      binaryEmbeddings_value_square f 2, binaryEmbeddings_value_commute f 0 1,
      binaryEmbeddings_value_commute f 0 2, binaryEmbeddings_value_commute f 1 2,
      binaryEmbeddings_value_ne_one f 0, binaryEmbeddings_value_ne_one f 1,
      binaryEmbeddings_value_ne f (by decide), binaryEmbeddings_value_ne_one f 2,
      binaryEmbeddings_value_ne f (by decide), binaryEmbeddings_value_ne f (by decide), by
        intro h
        apply binaryBasisElement_two_ne_mul
        apply f.property
        rw [map_mul]
        exact h⟩
  apply Nat.card_le_card_of_injective e
  intro f g h
  apply binaryEmbeddings_basis_injective 3
  funext i
  fin_cases i
  · exact congrArg (fun p : IndependentInvolutionTriples G => p.val.1) h
  · exact congrArg (fun p : IndependentInvolutionTriples G => p.val.2.1) h
  · exact congrArg (fun p : IndependentInvolutionTriples G => p.val.2.2) h

/-- The independent tuple caps bound the elementary subgroups of order at most eight. -/
theorem card_smallElementarySubgroups_le_866 {G : Type*} [Group G] [Finite G]
    (h₁ : Nat.card (NonidentityInvolutions G) ≤ 79)
    (h₂ : Nat.card (IndependentInvolutionPairs G) ≤ 2706)
    (h₃ : Nat.card (IndependentInvolutionTriples G) ≤ 56280) :
    Nat.card (SmallElementarySubgroups G) ≤ 866 := by
  classical
  let : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let F (i : Fin 4) := ElementarySubgroupsAtRank G i.val
  let : ∀ i, Finite (F i) := fun _ => Subtype.finite
  let forget (p : Σ i, F i) : SmallElementarySubgroups G :=
    ⟨p.2.val, p.2.property.1, p.2.property.2.trans_le
      (Nat.pow_le_pow_right (by decide) (show p.1.val ≤ 3 from Nat.le_of_lt_succ p.1.isLt))⟩
  have hsurj : Function.Surjective forget := by
    intro H
    obtain ⟨r, ⟨q⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one H.property.1
    have hH := (Nat.card_congr q.toEquiv).trans (card_binaryModel r)
    have hp : 2 ^ r ≤ 2 ^ 3 := hH ▸ H.property.2
    have hr : r ≤ 3 := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hp
    exact ⟨⟨⟨r, Nat.lt_succ_of_le hr⟩, H.val, H.property.1, hH⟩, Subtype.ext rfl⟩
  have hsum := Nat.card_le_card_of_surjective forget hsurj
  rw [Nat.card_sigma, Fin.sum_univ_four] at hsum
  have hzero : Nat.card (ElementarySubgroupsAtRank G 0) ≤ 1 := by
    apply Finite.card_le_one_iff_subsingleton.mpr
    constructor
    intro H K
    apply Subtype.ext
    have hH := H.val.eq_bot_of_card_eq (show Nat.card H.val = 1 from H.property.2)
    have hK := K.val.eq_bot_of_card_eq (show Nat.card K.val = 1 from K.property.2)
    exact hH.trans hK.symm
  have hgl₁ : Higman.glCard 1 = 1 := by norm_num [Higman.glCard, Fin.prod_univ_succ]
  have hgl₂ : Higman.glCard 2 = 6 := by norm_num [Higman.glCard, Fin.prod_univ_succ]
  have hgl₃ : Higman.glCard 3 = 168 := by norm_num [Higman.glCard, Fin.prod_univ_succ]
  have hb₁ := (card_elementarySubgroups_mul_glCard_le (G := G) 1).trans
    (card_binaryEmbeddings_one_le.trans h₁)
  have hb₂ := (card_elementarySubgroups_mul_glCard_le (G := G) 2).trans
    (card_binaryEmbeddings_two_le.trans h₂)
  have hb₃ := (card_elementarySubgroups_mul_glCard_le (G := G) 3).trans
    (card_binaryEmbeddings_three_le.trans h₃)
  rw [hgl₁, Nat.mul_one] at hb₁
  rw [hgl₂] at hb₂
  rw [hgl₃] at hb₃
  change Nat.card (SmallElementarySubgroups G) ≤
    Nat.card (ElementarySubgroupsAtRank G 0) + Nat.card (ElementarySubgroupsAtRank G 1) +
      Nat.card (ElementarySubgroupsAtRank G 2) + Nat.card (ElementarySubgroupsAtRank G 3) at hsum
  omega

/-- Enumerate the small elementary subgroups with padding by the trivial subgroup. -/
theorem exists_smallElementarySubgroup_cover_866 {G : Type*} [Group G] [Finite G]
    (h₁ : Nat.card (NonidentityInvolutions G) ≤ 79)
    (h₂ : Nat.card (IndependentInvolutionPairs G) ≤ 2706)
    (h₃ : Nat.card (IndependentInvolutionTriples G) ≤ 56280) :
    ∃ F : Fin 866 → Subgroup G, ∀ H : Subgroup G, (∀ x : H, x ^ 2 = 1) →
      Nat.card H ≤ 8 → ∃ i, H = F i := by
  let : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let S := SmallElementarySubgroups G
  let : Fintype S := Fintype.ofFinite S
  let e := Fintype.equivFin S
  have hS : Fintype.card S ≤ 866 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_smallElementarySubgroups_le_866 h₁ h₂ h₃
  let F (i : Fin 866) : Subgroup G :=
    if hi : i.val < Fintype.card S then (e.symm ⟨i.val, hi⟩).val else ⊥
  refine ⟨F, fun H hsq hcard => ?_⟩
  let s : S := ⟨H, hsq, hcard⟩
  let i := e s
  refine ⟨Fin.castLE hS i, ?_⟩
  change H = if hi : i.val < Fintype.card S then (e.symm ⟨i.val, hi⟩).val else ⊥
  rw [dite_eq_left i.isLt]
  exact congrArg Subtype.val (e.symm_apply_apply s).symm

abbrev OuterAutomorphisms (N : Type*) [Group N] :=
  MulAut N ⧸ (MulAut.conj : N →* MulAut N).range

/-- Apply the subgroup census to the existing marked rank-five extension count. -/
theorem binary_five_extension_classes_le_of_outer_tuple_census {N : Type} [Group N] [Finite N]
    (hmax : ∀ H : Subgroup (OuterAutomorphisms N), (∀ x : H, x ^ 2 = 1) → Nat.card H ≤ 8)
    (h₁ : Nat.card (NonidentityInvolutions (OuterAutomorphisms N)) ≤ 79)
    (h₂ : Nat.card (IndependentInvolutionPairs (OuterAutomorphisms N)) ≤ 2706)
    (h₃ : Nat.card (IndependentInvolutionTriples (OuterAutomorphisms N)) ≤ 56280) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))) 512 ≤
      866 * Nat.card (Subgroup.center N) ^ 15 := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  obtain ⟨F, hF⟩ := exists_smallElementarySubgroup_cover_866 h₁ h₂ h₃
  apply binary_five_extension_classes_le_of_outer_image_cover F
  intro H hsq
  have hcard := hmax H hsq
  obtain ⟨i, hi⟩ := hF H hsq hcard
  exact ⟨i, hi, hcard⟩

end Erdos1160

/-- info: 'Erdos1160.card_smallElementarySubgroups_le_866' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_smallElementarySubgroups_le_866

/-- info: 'Erdos1160.exists_smallElementarySubgroup_cover_866' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_smallElementarySubgroup_cover_866

/-- info: 'Erdos1160.binary_five_extension_classes_le_of_outer_tuple_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binary_five_extension_classes_le_of_outer_tuple_census
