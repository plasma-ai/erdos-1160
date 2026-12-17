module

public import Erdos1160.DihedralDisplacementNormal
public import Erdos1160.TernaryDisplacementFrattini
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Quotient and reconstruction from the rotation normalizer

When the rotation fixes the binary kernel's Frattini subgroup pointwise,
the rotation normalizer and the displacement image multiply onto the
extension. Their intersection gives the kernel of the multiplication map.
-/

@[expose] public section

namespace GroupExtension.DihedralLifts

open Subgroup

variable {N G : Type*} [Group N] [Group G]
variable {S : GroupExtension N G (DihedralGroup 3)}

/-- The normalizer of the cyclic rotation subgroup. -/
abbrev rotationNormalizer (d : S.DihedralLifts) : Subgroup G :=
  normalizer (zpowers d.rotation : Set G)

/-- The image in the extension of the displacement subgroup of the rotation. -/
noncomputable abbrev rotationDisplacementImage (d : S.DihedralLifts) : Subgroup G :=
  (Erdos1160.displacementSubgroup (S.conjAct d.rotation)).map S.inl

instance (d : S.DihedralLifts) : d.rotationDisplacementImage.Normal :=
  d.normal_map_displacementSubgroup_rotation

/-- The projection to the displacement quotient restricts to a surjection
on the rotation normalizer. -/
theorem rotationNormalizer_surjective_displacementQuotient [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    Function.Surjective
      ((QuotientGroup.mk' d.rotationDisplacementImage).comp d.rotationNormalizer.subtype) := by
  let T := d.rotationNormalizer
  let M := d.rotationDisplacementImage
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
  have hg : g ∈ T ⊔ M := by
    rw [d.rotation_normalizer_sup_displacements_eq_top hN hfix]
    exact mem_top g
  obtain ⟨t, ht, m, hm, rfl⟩ := mem_sup_of_normal_right.mp hg
  refine ⟨⟨t, ht⟩, ?_⟩
  change QuotientGroup.mk' M t = QuotientGroup.mk' M (t * m)
  rw [map_mul]
  change QuotientGroup.mk' M t = QuotientGroup.mk' M t * (m : G ⧸ M)
  rw [(QuotientGroup.eq_one_iff m).mpr hm, mul_one]

/-- The quotient of the extension by the displacement image is the rotation
normalizer modulo its intersection with that image. -/
noncomputable def rotationNormalizerQuotientEquiv [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    d.rotationNormalizer ⧸ d.rotationDisplacementImage.subgroupOf d.rotationNormalizer ≃*
      G ⧸ d.rotationDisplacementImage := by
  let f := (QuotientGroup.mk' d.rotationDisplacementImage).comp d.rotationNormalizer.subtype
  have hker : d.rotationDisplacementImage.subgroupOf d.rotationNormalizer = f.ker := by
    ext t
    exact (QuotientGroup.eq_one_iff (N := d.rotationDisplacementImage) (t : G)).symm
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f
      (d.rotationNormalizer_surjective_displacementQuotient hN hfix))

/-- The rotation normalizer acts on the displacement image by conjugation. -/
noncomputable def rotationNormalizerAction (d : S.DihedralLifts) :
    d.rotationNormalizer →* MulAut d.rotationDisplacementImage :=
  d.rotationDisplacementImage.normalizerMonoidHom.comp
    (inclusion (S.normalizer_zpowers_le_normalizer_map_displacementSubgroup d.rotation))

/-- The binary kernel of the rotation normalizer acts trivially on the
displacement image. -/
theorem ker_rightHom_le_ker_rotationNormalizerAction [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    (S.rightHom.comp d.rotationNormalizer.subtype).ker ≤ d.rotationNormalizerAction.ker := by
  let a := S.conjAct d.rotation
  have ha3 : a ^ 3 = 1 := by
    rw [show a = S.conjAct d.rotation from rfl, ← map_pow, d.rotation_cube, map_one]
  intro t ht
  rw [rotationNormalizerAction, ← MonoidHom.comap_ker, normalizerMonoidHom_ker]
  change (t : G) ∈ centralizer (d.rotationDisplacementImage : Set G)
  have ht' : (t : G) ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom]
    exact ht
  obtain ⟨n, hn⟩ := ht'
  have hnfix : a n = n := by
    have hn' : n ∈ d.rotationNormalizer.comap S.inl := by
      change S.inl n ∈ d.rotationNormalizer
      rw [hn]
      exact t.property
    rwa [d.rotation_normalizer_comap_inl_eq] at hn'
  apply mem_centralizer_iff.mpr
  rintro _ ⟨m, hm, rfl⟩
  have hc := mem_centralizer_iff.mp
    (Erdos1160.displacementSubgroup_le_centralizer_fixed hN a ha3 hfix hm) n hnfix
  rw [← hn, ← map_mul, ← map_mul, hc]

/-- The action of the rotation normalizer on the displacement image factors
through the dihedral quotient. -/
theorem exists_dihedral_action_on_rotationDisplacementImage [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    ∃ φ : DihedralGroup 3 →* MulAut d.rotationDisplacementImage,
      φ.comp (S.rightHom.comp d.rotationNormalizer.subtype) = d.rotationNormalizerAction := by
  let f := S.rightHom.comp d.rotationNormalizer.subtype
  let h := d.rightHom_surjective_on_rotation_normalizer
  let g : {g : d.rotationNormalizer →* MulAut d.rotationDisplacementImage // f.ker ≤ g.ker} :=
    ⟨d.rotationNormalizerAction, d.ker_rightHom_le_ker_rotationNormalizerAction hN hfix⟩
  exact ⟨f.liftOfSurjective h g,
    f.liftOfRightInverse_comp _ (Function.rightInverse_surjInv h) g⟩

/-- Multiplication maps the semidirect product of the displacement image and
the rotation normalizer into the extension. -/
noncomputable def rotationDisplacementProduct (d : S.DihedralLifts) :
    d.rotationDisplacementImage ⋊[d.rotationNormalizerAction] d.rotationNormalizer →* G :=
  SemidirectProduct.monoidHomSubgroup
    (S.normalizer_zpowers_le_normalizer_map_displacementSubgroup d.rotation)

/-- The multiplication map from the semidirect product reaches the whole extension. -/
theorem rotationDisplacementProduct_surjective [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    Function.Surjective d.rotationDisplacementProduct := by
  let T := d.rotationNormalizer
  let M := d.rotationDisplacementImage
  intro g
  have hg : g ∈ M ⊔ T := by
    rw [sup_comm, d.rotation_normalizer_sup_displacements_eq_top hN hfix]
    exact mem_top g
  obtain ⟨m, hm, t, ht, rfl⟩ := mem_sup_of_normal_left.mp hg
  exact ⟨⟨⟨m, hm⟩, ⟨t, ht⟩⟩, rfl⟩

/-- The kernel of multiplication consists of the pairs with inverse
coordinates in the intersection. -/
theorem mem_ker_rotationDisplacementProduct_iff (d : S.DihedralLifts)
    (x : d.rotationDisplacementImage ⋊[d.rotationNormalizerAction] d.rotationNormalizer) :
    x ∈ d.rotationDisplacementProduct.ker ↔ (x.left : G) = (x.right : G)⁻¹ :=
  mul_eq_one_iff_eq_inv

/-- The inverse diagonal in the kernel of multiplication is isomorphic to
the intersection, by projection onto the rotation normalizer. -/
noncomputable def rotationDisplacementKernelEquiv (d : S.DihedralLifts) :
    d.rotationDisplacementProduct.ker ≃*
      d.rotationDisplacementImage.subgroupOf d.rotationNormalizer := by
  let f : d.rotationDisplacementProduct.ker →*
      d.rotationDisplacementImage.subgroupOf d.rotationNormalizer :=
    { toFun := fun x => ⟨x.val.right, by
        have hx := d.mem_ker_rotationDisplacementProduct_iff x.val |>.mp x.property
        exact d.rotationDisplacementImage.inv_mem_iff.mp (hx ▸ x.val.left.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    have hr : x.val.right = y.val.right := congrArg Subtype.val h
    have hx := d.mem_ker_rotationDisplacementProduct_iff x.val |>.mp x.property
    have hy := d.mem_ker_rotationDisplacementProduct_iff y.val |>.mp y.property
    apply Subtype.ext
    have he := congrArg (fun t : d.rotationNormalizer => (t : G)⁻¹) hr
    exact SemidirectProduct.ext (Subtype.ext (hx.trans (he.trans hy.symm))) hr
  · intro t
    have ht : (t.val : G) ∈ d.rotationDisplacementImage := t.property
    refine ⟨⟨⟨⟨(t.val : G)⁻¹, d.rotationDisplacementImage.inv_mem ht⟩, t.val⟩, ?_⟩, rfl⟩
    exact (d.mem_ker_rotationDisplacementProduct_iff _).mpr rfl

/-- The extension is the quotient of the semidirect product by the inverse
diagonal of the intersection. -/
noncomputable def rotationDisplacementProductQuotientEquiv [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    (d.rotationDisplacementImage ⋊[d.rotationNormalizerAction] d.rotationNormalizer) ⧸
      d.rotationDisplacementProduct.ker ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective d.rotationDisplacementProduct
    (d.rotationDisplacementProduct_surjective hN hfix)

/-- The cardinality of the extension is the product of the two subgroup
cardinalities divided by the cardinality of their intersection. -/
theorem card_mul_rotationDisplacementIntersection [Finite N] [Finite G] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    Nat.card (d.rotationDisplacementImage.subgroupOf d.rotationNormalizer) * Nat.card G =
      Nat.card d.rotationDisplacementImage * Nat.card d.rotationNormalizer := by
  have hc := Subgroup.card_ker_mul_card_range d.rotationDisplacementProduct
  rw [Nat.card_congr d.rotationDisplacementKernelEquiv.toEquiv,
    MonoidHom.range_eq_top.mpr (d.rotationDisplacementProduct_surjective hN hfix),
    Nat.card_congr Subgroup.topEquiv.toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod] at hc
  exact hc

/-- In the displacement image the intersection with the rotation normalizer
corresponds to the intrinsic Frattini subgroup of the displacements. -/
theorem rotationNormalizer_subgroupOf_displacementImage_eq [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    d.rotationNormalizer.subgroupOf d.rotationDisplacementImage =
      (frattini (Erdos1160.displacementSubgroup (S.conjAct d.rotation))).map
        (S.inl.subgroupMap (Erdos1160.displacementSubgroup (S.conjAct d.rotation))) := by
  let a := S.conjAct d.rotation
  let D := Erdos1160.displacementSubgroup a
  have ha3 : a ^ 3 = 1 := by
    rw [show a = S.conjAct d.rotation from rfl, ← map_pow, d.rotation_cube, map_one]
  rw [← Erdos1160.displacementSubgroup_fixed_eq_frattini hN a ha3 hfix]
  ext x
  change (x : G) ∈ d.rotationNormalizer ↔
    ∃ y : D, a y = y ∧ S.inl.subgroupMap D y = x
  obtain ⟨y, rfl⟩ := S.inl.subgroupMap_surjective D x
  have hz : S.inl (y : N) ∈ d.rotationNormalizer ↔ a y = y := by
    change (y : N) ∈ d.rotationNormalizer.comap S.inl ↔ _
    rw [d.rotation_normalizer_comap_inl_eq]
    rfl
  change S.inl (y : N) ∈ d.rotationNormalizer ↔ _
  rw [hz]
  constructor
  · intro h
    exact ⟨y, h, rfl⟩
  · rintro ⟨z, hz, h⟩
    rwa [S.inl.subgroupMap_injective D S.inl_injective h] at hz

/-- The intersection is central in the displacement image. -/
theorem rotationNormalizer_subgroupOf_displacementImage_le_center [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    d.rotationNormalizer.subgroupOf d.rotationDisplacementImage ≤
      center d.rotationDisplacementImage := by
  rw [d.rotationNormalizer_subgroupOf_displacementImage_eq hN hfix]
  let D := Erdos1160.displacementSubgroup (S.conjAct d.rotation)
  exact (map_mono (Erdos1160.displacementSubgroup_frattini_le_center hN _ hfix)).trans
    (map_center_le_center (S.inl.subgroupMap_surjective D))

/-- The intersection of the rotation normalizer and the displacement image
is an elementary abelian 2-group. -/
theorem rotationDisplacementIntersection_binary_coordinates [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    ∃ k : ℕ, Nonempty (d.rotationNormalizer.subgroupOf d.rotationDisplacementImage ≃*
      Multiplicative (Fin k → ZMod 2)) := by
  let a := S.conjAct d.rotation
  let D := Erdos1160.displacementSubgroup a
  let f := S.inl.subgroupMap D
  have ha3 : a ^ 3 = 1 := by
    rw [show a = S.conjAct d.rotation from rfl, ← map_pow, d.rotation_cube, map_one]
  obtain ⟨k, ⟨e⟩⟩ := Erdos1160.displacementSubgroup_frattini_binary_coordinates hN a ha3 hfix
  let u := (frattini D).equivMapOfInjective f (S.inl.subgroupMap_injective D S.inl_injective)
  exact ⟨k, ⟨(MulEquiv.subgroupCongr (d.rotationNormalizer_subgroupOf_displacementImage_eq hN hfix)).trans
    (u.symm.trans e)⟩⟩

end GroupExtension.DihedralLifts

/-- info: 'GroupExtension.DihedralLifts.rotationNormalizerQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotationNormalizerQuotientEquiv

/-- info: 'GroupExtension.DihedralLifts.exists_dihedral_action_on_rotationDisplacementImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.exists_dihedral_action_on_rotationDisplacementImage

/-- info: 'GroupExtension.DihedralLifts.rotationDisplacementKernelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotationDisplacementKernelEquiv

/-- info: 'GroupExtension.DihedralLifts.rotationDisplacementProductQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotationDisplacementProductQuotientEquiv

/-- info: 'GroupExtension.DihedralLifts.card_mul_rotationDisplacementIntersection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.card_mul_rotationDisplacementIntersection

/-- info: 'GroupExtension.DihedralLifts.rotationNormalizer_subgroupOf_displacementImage_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotationNormalizer_subgroupOf_displacementImage_eq

/-- info: 'GroupExtension.DihedralLifts.rotationNormalizer_subgroupOf_displacementImage_le_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotationNormalizer_subgroupOf_displacementImage_le_center

/-- info: 'GroupExtension.DihedralLifts.rotationDisplacementIntersection_binary_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotationDisplacementIntersection_binary_coordinates
