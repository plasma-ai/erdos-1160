module

public import Erdos1160.DihedralRotationNormal
public import Erdos1160.BinaryFrattiniFixedTernaryAction

/-!
# The rotation normalizer in a dihedral extension

The normalized lifts supply representatives in the rotation normalizer
for every element of the quotient. The part of the kernel in the
normalizer is precisely the subgroup fixed by the rotation.
-/

@[expose] public section

namespace GroupExtension.DihedralLifts

variable {N G : Type*} [Group N] [Group G]
variable {S : GroupExtension N G (DihedralGroup 3)}

/-- The rotation normalizer surjects onto the dihedral quotient. -/
theorem rightHom_surjective_on_rotation_normalizer (d : S.DihedralLifts) :
    Function.Surjective (S.rightHom.comp
      (Subgroup.normalizer (Subgroup.zpowers d.rotation : Set G)).subtype) := by
  let R := Subgroup.zpowers d.rotation
  let T := Subgroup.normalizer (R : Set G)
  have hrot : d.rotation ∈ T := Subgroup.le_normalizer (Subgroup.mem_zpowers _)
  have href : d.reflection ∈ T := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj d.reflection).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (d.reflection * d.rotation * d.reflection⁻¹) = R
    rw [d.conjugation, Subgroup.zpowers_inv]
  intro q
  refine ⟨⟨d.toSection q, ?_⟩, d.toSection.rightInverse_rightHom q⟩
  cases q with
  | r i => exact T.pow_mem hrot i.val
  | sr i => exact T.mul_mem href (T.pow_mem hrot i.val)

/-- Elements of the kernel normalize the rotation subgroup exactly when
the rotation fixes them. -/
theorem rotation_normalizer_comap_inl_eq (d : S.DihedralLifts) :
    (Subgroup.normalizer (Subgroup.zpowers d.rotation : Set G)).comap S.inl =
      (S.conjAct d.rotation).toMonoidHom.eqLocus (MonoidHom.id N) := by
  let R := Subgroup.zpowers d.rotation
  ext n
  change S.inl n ∈ Subgroup.normalizer (R : Set G) ↔ S.conjAct d.rotation n = n
  constructor
  · intro hn
    have hm : S.inl n * d.rotation * (S.inl n)⁻¹ ∈ R :=
      (Subgroup.mem_normalizer_iff.mp hn d.rotation).mp (Subgroup.mem_zpowers _)
    have he := d.rightHom_injOn_zpowers_rotation hm (Subgroup.mem_zpowers d.rotation) (by simp)
    apply S.inl_injective
    rw [S.inl_conjAct_comm]
    exact mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp he).symm
  · intro hn
    have he : d.rotation * S.inl n * d.rotation⁻¹ = S.inl n := by
      rw [← S.inl_conjAct_comm, hn]
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj (S.inl n)).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (S.inl n * d.rotation * (S.inl n)⁻¹) = R
    rw [show S.inl n * d.rotation * (S.inl n)⁻¹ = d.rotation from
      mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp he).symm]


/-- The rotation normalizer has six times as many elements as the subgroup
of the binary kernel fixed by the rotation. -/
theorem card_rotation_normalizer [Finite G] (d : S.DihedralLifts) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers d.rotation : Set G)) =
      Nat.card ((S.conjAct d.rotation).toMonoidHom.eqLocus (MonoidHom.id N)) * 6 := by
  let T := Subgroup.normalizer (Subgroup.zpowers d.rotation : Set G)
  let H := (S.conjAct d.rotation).toMonoidHom.eqLocus (MonoidHom.id N)
  let f := S.rightHom.comp T.subtype
  have hT : T.comap S.inl = H := d.rotation_normalizer_comap_inl_eq
  let j (x : H) : f.ker :=
    ⟨⟨S.inl x, show x.val ∈ T.comap S.inl by rw [hT]; exact x.property⟩,
      MonoidHom.mem_ker.mpr (by simp [f])⟩
  have hj : Function.Bijective j := by
    constructor
    · intro x y h
      exact Subtype.ext (S.inl_injective (congrArg (fun z : f.ker => (z.val : G)) h))
    · intro y
      have hy : (y.val : G) ∈ S.inl.range := by
        rw [S.range_inl_eq_ker_rightHom]
        exact y.property
      obtain ⟨x, hx⟩ := hy
      have hxH : x ∈ H := by
        rw [← hT]
        change S.inl x ∈ T
        rw [hx]
        exact y.val.property
      exact ⟨⟨x, hxH⟩, Subtype.ext (Subtype.ext hx)⟩
  have hker : Nat.card f.ker = Nat.card H := (Nat.card_congr (Equiv.ofBijective j hj)).symm
  change Nat.card T = Nat.card H * 6
  rw [← Subgroup.card_ker_mul_card_range f, hker,
    MonoidHom.range_eq_top.mpr d.rightHom_surjective_on_rotation_normalizer,
    Nat.card_congr Subgroup.topEquiv.toEquiv, DihedralGroup.nat_card]

/-- When the rotation fixes the Frattini subgroup pointwise, the rotation
normalizer and the displacement subgroup generate the entire extension. -/
theorem rotation_normalizer_sup_displacements_eq_top [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x) :
    Subgroup.normalizer (Subgroup.zpowers d.rotation : Set G) ⊔
      (Erdos1160.displacementSubgroup (S.conjAct d.rotation)).map S.inl = ⊤ := by
  let T := Subgroup.normalizer (Subgroup.zpowers d.rotation : Set G)
  let a := S.conjAct d.rotation
  let H := a.toMonoidHom.eqLocus (MonoidHom.id N)
  let M := Erdos1160.displacementSubgroup a
  have hcube : a ^ 3 = 1 := by rw [show a = S.conjAct d.rotation from rfl, ← map_pow, d.rotation_cube, map_one]
  have hjoin : H ⊔ M = ⊤ := Erdos1160.fixed_sup_displacementSubgroup_eq_top hN a hcube hfix
  have hH : H.map S.inl ≤ T := by
    rw [Subgroup.map_le_iff_le_comap, d.rotation_normalizer_comap_inl_eq]
  have hN' : S.inl.range ≤ T ⊔ M.map S.inl := calc
    _ = (H ⊔ M).map S.inl := by rw [hjoin, Subgroup.map_top]
    _ ≤ _ := by
      rw [Subgroup.map_sup]
      exact sup_le_sup_right hH _
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨t, ht⟩ := d.rightHom_surjective_on_rotation_normalizer (S.rightHom x)
  have hz : x * (t : G)⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv]
    exact mul_inv_eq_one.mpr ht.symm
  change x ∈ T ⊔ M.map S.inl
  simpa only [inv_mul_cancel_right] using (T ⊔ M.map S.inl).mul_mem (hN' hz)
    ((show T ≤ T ⊔ M.map S.inl from le_sup_left) t.property)

end GroupExtension.DihedralLifts

/-- info: 'GroupExtension.DihedralLifts.rightHom_surjective_on_rotation_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rightHom_surjective_on_rotation_normalizer

/-- info: 'GroupExtension.DihedralLifts.rotation_normalizer_comap_inl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotation_normalizer_comap_inl_eq

/-- info: 'GroupExtension.DihedralLifts.card_rotation_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.card_rotation_normalizer

/-- info: 'GroupExtension.DihedralLifts.rotation_normalizer_sup_displacements_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotation_normalizer_sup_displacements_eq_top
