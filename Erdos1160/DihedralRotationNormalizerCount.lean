module

public import Erdos1160.DihedralDisplacementQuotient
public import Erdos1160.NormalThreeRankCount
public import Erdos1160.DihedralBinaryKernelCount

/-!
# Counting rotation normalizers with their dihedral quotient maps

The preimage of the standard reflection subgroup is a Sylow two
complement to the rotation subgroup. Its binary character determines
both the semidirect product and the map onto the dihedral quotient.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory Subgroup

/-- The rotation subgroup of the standard dihedral quotient. -/
abbrev dihedralRotations : Subgroup (DihedralGroup 3) :=
  zpowers (DihedralGroup.r 1)

/-- The reflection subgroup used to mark the complement. -/
abbrev dihedralReflection : Subgroup (DihedralGroup 3) :=
  zpowers (DihedralGroup.sr 0)

private theorem card_dihedralRotations : Nat.card dihedralRotations = 3 := by
  rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]

private theorem card_dihedralReflection : Nat.card dihedralReflection = 2 := by
  rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]

instance : dihedralRotations.Normal := by
  apply normal_of_index_eq_two
  have h := dihedralRotations.card_mul_index
  rw [card_dihedralRotations, DihedralGroup.nat_card] at h
  omega

/-- The action on rotations through the binary character of a complement. -/
def dihedralNormalizerAction {P : Type*} [Group P] (χ : P →* dihedralReflection) :
    P →* MulAut dihedralRotations :=
  (dihedralRotations.normalizerMonoidHom.comp (inclusion le_normalizer_of_normal)).comp χ

/-- The marked quotient of the model associated to a binary character. -/
def dihedralNormalizerQuotient {P : Type*} [Group P] (χ : P →* dihedralReflection) :
    dihedralRotations ⋊[dihedralNormalizerAction χ] P →* DihedralGroup 3 :=
  SemidirectProduct.lift dihedralRotations.subtype (dihedralReflection.subtype.comp χ) (by
    intro x
    ext y
    rfl)

/-- A surjective reflection character has an index-two kernel. -/
theorem index_ker_reflection_character {P : Type*} [Group P]
    (χ : P →* dihedralReflection) (hχ : Function.Surjective χ) : χ.ker.index = 2 := by
  rw [index_ker, MonoidHom.range_eq_top.mpr hχ, Nat.card_congr topEquiv.toEquiv,
    card_dihedralReflection]

/-- A binary group of order `2 ^ a` has at most `2 ^ a - 1` surjective
characters to the standard reflection subgroup. -/
theorem card_surjective_reflection_characters_le {P : Type*} [Group P] [Finite P]
    {a : ℕ} (hP : Nat.card P = 2 ^ a) :
    Nat.card {χ : P →* dihedralReflection // Function.Surjective χ} ≤ 2 ^ a - 1 := by
  let : Finite (P →* dihedralReflection) :=
    Finite.of_injective (fun f : P →* dihedralReflection => (f : P → dihedralReflection))
      DFunLike.coe_injective
  have hbound : Nat.card (P →* dihedralReflection) ≤ 2 ^ a := by
    have h := card_monoidHom_le_card_pow_rank P dihedralReflection
    rw [card_dihedralReflection] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (rank_le_of_card_two_pow P hP))
  have hne (χ : P →* dihedralReflection) (hχ : Function.Surjective χ) : χ ≠ 1 := by
    intro he
    obtain ⟨x, hx⟩ := hχ ⟨DihedralGroup.sr 0, mem_zpowers _⟩
    rw [he, MonoidHom.one_apply] at hx
    exact (by decide : (1 : DihedralGroup 3) ≠ DihedralGroup.sr 0) (congrArg Subtype.val hx)
  let A : Set (P →* dihedralReflection) := {1}
  have hc : Nat.card ↥(Aᶜ : Set (P →* dihedralReflection)) = Nat.card (P →* dihedralReflection) - 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]
  refine (Nat.card_le_card_of_injective
    (fun χ : {χ : P →* dihedralReflection // Function.Surjective χ} =>
      (⟨χ.val, hne χ.val χ.property⟩ : ↥(Aᶜ : Set (P →* dihedralReflection)))) ?_).trans ?_
  · intro x y h
    exact Subtype.ext (congrArg (fun z : ↥(Aᶜ : Set (P →* dihedralReflection)) => z.val) h)
  · rw [hc]
    exact Nat.sub_le_sub_right hbound _

/-- A family of binary groups with surjective reflection characters covers
all such marked groups of order `2 ^ a`. -/
theorem exists_reflection_character_cover (a : ℕ) :
    ∃ n ≤ (2 ^ a - 1) * g (2 ^ a),
      ∃ P : Fin n → FiniteGrp.{0}, ∃ χ : ∀ j, P j →* dihedralReflection,
        (∀ j, Nat.card (P j) = 2 ^ a ∧ Function.Surjective (χ j)) ∧
        ∀ (Q : FiniteGrp.{0}), Nat.card Q = 2 ^ a →
          ∀ φ : Q →* dihedralReflection, Function.Surjective φ →
          ∃ j, ∃ e : Q ≃* P j, (χ j).comp e.toMonoidHom = φ := by
  classical
  let C := cls '' {P : FiniteGrp.{0} | Nat.card P = 2 ^ a}
  let : Finite C := (classes_finite _).to_subtype
  let : Fintype C := Fintype.ofFinite _
  let P (c : C) : FiniteGrp.{0} := c.property.choose
  have hP (c : C) : Nat.card (P c) = 2 ^ a := c.property.choose_spec.1
  have hcls (c : C) : cls (P c) = c.val := c.property.choose_spec.2
  let (c : C) : Finite (P c →* dihedralReflection) :=
    Finite.of_injective (fun f : P c →* dihedralReflection => (f : P c → dihedralReflection))
      DFunLike.coe_injective
  let I := Σ c : C, {χ : P c →* dihedralReflection // Function.Surjective χ}
  have hI : Nat.card I ≤ (2 ^ a - 1) * g (2 ^ a) := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : C, (2 ^ a - 1) := Finset.sum_le_sum fun c _ =>
        card_surjective_reflection_characters_le (hP c)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        rfl
  let e := Finite.equivFin I
  refine ⟨Nat.card I, hI, fun j => P (e.symm j).1, fun j => (e.symm j).2.val,
    fun j => ⟨hP _, (e.symm j).2.property⟩, ?_⟩
  intro Q hQ φ hφ
  let c : C := ⟨cls Q, Q, hQ, rfl⟩
  obtain ⟨u⟩ := (cls_eq_iff Q (P c)).mp (hcls c).symm
  let i : I := ⟨c, φ.comp u.symm.toMonoidHom, hφ.comp u.symm.surjective⟩
  let covered (i : I) := ∃ u : Q ≃* P i.1, i.2.val.comp u.toMonoidHom = φ
  have hi : covered i := by
    refine ⟨u, ?_⟩
    apply MonoidHom.ext
    intro x
    exact congrArg φ (u.symm_apply_apply x)
  exact ⟨e i, (congrArg covered (e.symm_apply_apply i)).mpr hi⟩

end Erdos1160

namespace GroupExtension.DihedralLifts

open CategoryTheory Subgroup Erdos1160

variable {N G : Type} [Group N] [Group G]
variable {S : GroupExtension N G (DihedralGroup 3)}

/-- The rotation normalizer has a marked model coming from a complement and
its surjective character to the standard reflection subgroup. -/
theorem exists_rotationNormalizer_marked_model [Finite G] (d : S.DihedralLifts) {h : ℕ}
    (hH : Nat.card ((S.conjAct d.rotation).toMonoidHom.eqLocus (MonoidHom.id N)) = 2 ^ h) :
    ∃ P : FiniteGrp.{0}, Nat.card P = 2 ^ (h + 1) ∧
      ∃ χ : P →* dihedralReflection, Function.Surjective χ ∧
        ∃ e : d.rotationNormalizer ≃* dihedralRotations ⋊[dihedralNormalizerAction χ] P,
          (dihedralNormalizerQuotient χ).comp e.toMonoidHom =
            S.rightHom.comp d.rotationNormalizer.subtype := by
  let T := d.rotationNormalizer
  let p := S.rightHom.comp T.subtype
  let R := (zpowers d.rotation).subgroupOf T
  let E := dihedralReflection.comap p
  let χ := p.subgroupComap dihedralReflection
  have hp : Function.Surjective p := d.rightHom_surjective_on_rotation_normalizer
  have hχ : Function.Surjective χ := p.subgroupComap_surjective _ hp
  let : R.Normal := normal_subgroupOf_of_le_normalizer le_rfl
  have hRle : zpowers d.rotation ≤ T := le_normalizer
  have hR : Nat.card R = 3 :=
    (Nat.card_congr (subgroupOfEquivOfLe hRle).toEquiv).trans d.card_zpowers_rotation
  have hT : Nat.card T = 2 ^ h * 6 := by rw [d.card_rotation_normalizer, hH]
  have hpker : Nat.card p.ker = 2 ^ h := by
    have hc := Subgroup.card_ker_mul_card_range p
    rw [MonoidHom.range_eq_top.mpr hp, Nat.card_congr topEquiv.toEquiv, DihedralGroup.nat_card, hT] at hc
    omega
  have hle : p.ker ≤ E := fun x hx => by
    change p x ∈ dihedralReflection
    rw [MonoidHom.mem_ker.mp hx]
    exact one_mem _
  have hker : χ.ker = p.ker.subgroupOf E := by
    ext x
    exact Subtype.ext_iff
  have hE : Nat.card E = 2 ^ (h + 1) := by
    have hc := Subgroup.card_ker_mul_card_range χ
    rw [hker, Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv, hpker,
      MonoidHom.range_eq_top.mpr hχ, Nat.card_congr topEquiv.toEquiv, card_dihedralReflection] at hc
    rw [pow_succ]
    exact hc.symm
  have hc : R.IsComplement' E :=
    isComplement'_of_coprime (by rw [hR, hE, hT, pow_succ]; omega)
      (by rw [hR, hE]; exact (by decide : Nat.Coprime 3 2).pow_right _)
  let f := p.comp R.subtype
  have hrange : f.range = dihedralRotations := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    change ((zpowers d.rotation).subgroupOf T).map (S.rightHom.comp T.subtype) = _
    rw [← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hRle, MonoidHom.map_zpowers,
      d.rightHom_rotation]
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext (d.rightHom_injOn_zpowers_rotation x.property y.property hxy))
  let u : R ≃* dihedralRotations :=
    (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hrange)
  let ψ : E →* MulAut R :=
    R.normalizerMonoidHom.comp (inclusion (R.normalizer_eq_top ▸ le_top))
  have hact (x : E) :
      (ψ x).trans u = u.trans (dihedralNormalizerAction χ x) := by
    ext y
    change p ((x : T) * (y : T) * (x : T)⁻¹) = p x * p y * (p x)⁻¹
    simp only [map_mul, map_inv]
  let e := (SemidirectProduct.mulEquivSubgroup hc).symm.trans
    (SemidirectProduct.congr (φ₁ := ψ) (φ₂ := dihedralNormalizerAction χ)
      u (MulEquiv.refl E) hact)
  refine ⟨FiniteGrp.of E, hE, χ, hχ, e, ?_⟩
  ext t
  obtain ⟨x, rfl⟩ := (SemidirectProduct.mulEquivSubgroup hc).surjective t
  change dihedralNormalizerQuotient χ
      ((SemidirectProduct.congr (φ₁ := ψ) (φ₂ := dihedralNormalizerAction χ)
        u (MulEquiv.refl E) hact) ((SemidirectProduct.mulEquivSubgroup hc).symm
          ((SemidirectProduct.mulEquivSubgroup hc) x))) =
    p ((SemidirectProduct.mulEquivSubgroup hc) x)
  rw [MulEquiv.symm_apply_apply]
  change p x.left * p x.right = p ((x.left : T) * (x.right : T))
  rw [map_mul]

/-- At fixed subgroup order `2 ^ h`, at most
`(2 ^ (h + 1) - 1) * g (2 ^ (h + 1))` models cover the rotation
normalizers together with their maps to the fixed dihedral quotient. -/
theorem exists_rotationNormalizer_marked_cover (h : ℕ) :
    ∃ n ≤ (2 ^ (h + 1) - 1) * g (2 ^ (h + 1)),
      ∃ P : Fin n → FiniteGrp.{0}, ∃ χ : ∀ j, P j →* dihedralReflection,
        (∀ j, Nat.card (P j) = 2 ^ (h + 1) ∧ Function.Surjective (χ j)) ∧
        ∀ {N G : Type} [Group N] [Group G] [Finite G]
          {S : GroupExtension N G (DihedralGroup 3)} (d : S.DihedralLifts),
          Nat.card ((S.conjAct d.rotation).toMonoidHom.eqLocus (MonoidHom.id N)) = 2 ^ h →
          ∃ j, ∃ e : d.rotationNormalizer ≃* dihedralRotations ⋊[dihedralNormalizerAction (χ j)] (P j),
            (dihedralNormalizerQuotient (χ j)).comp e.toMonoidHom =
              S.rightHom.comp d.rotationNormalizer.subtype := by
  obtain ⟨n, hn, P, χ, hP, hcover⟩ := exists_reflection_character_cover (h + 1)
  refine ⟨n, hn, P, χ, hP, ?_⟩
  intro N G _ _ _ S d hH
  obtain ⟨Q, hQ, φ, hφ, u, hu⟩ := d.exists_rotationNormalizer_marked_model hH
  obtain ⟨j, v, hv⟩ := hcover Q hQ φ hφ
  have hv' (x : Q) : χ j (v x) = φ x := DFunLike.congr_fun hv x
  let w := SemidirectProduct.congr (φ₁ := dihedralNormalizerAction φ)
    (φ₂ := dihedralNormalizerAction (χ j)) (MulEquiv.refl dihedralRotations) v (by
      intro x
      have ha : dihedralNormalizerAction φ x = dihedralNormalizerAction (χ j) (v x) := by
        unfold dihedralNormalizerAction
        simp only [MonoidHom.comp_apply, hv']
      rw [ha]
      rfl)
  have hw : (dihedralNormalizerQuotient (χ j)).comp w.toMonoidHom =
      dihedralNormalizerQuotient φ := by
    ext x
    change (x.left : DihedralGroup 3) * (χ j (v x.right) : DihedralGroup 3) =
      (x.left : DihedralGroup 3) * (φ x.right : DihedralGroup 3)
    rw [hv']
  refine ⟨j, u.trans w, ?_⟩
  change (dihedralNormalizerQuotient (χ j)).comp (w.toMonoidHom.comp u.toMonoidHom) =
    S.rightHom.comp d.rotationNormalizer.subtype
  rw [← MonoidHom.comp_assoc, hw, hu]

end GroupExtension.DihedralLifts

/-- info: 'Erdos1160.card_surjective_reflection_characters_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_surjective_reflection_characters_le

/-- info: 'Erdos1160.exists_reflection_character_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_reflection_character_cover

/-- info: 'GroupExtension.DihedralLifts.exists_rotationNormalizer_marked_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.exists_rotationNormalizer_marked_model

/-- info: 'GroupExtension.DihedralLifts.exists_rotationNormalizer_marked_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.exists_rotationNormalizer_marked_cover
