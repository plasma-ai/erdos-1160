module

public import Erdos1160.DihedralDisplacementQuotient
public import Erdos1160.NormalThreeRankCount
public import Erdos1160.DihedralBinaryKernelCount

/-!
# Gluing a displacement group to a marked rotation normalizer

The marked normalizer determines the action through its dihedral quotient.
The quotient of the semidirect product is determined by a map from the
Frattini subgroup of the displacement group to the marked normalizer.
-/

@[expose] public section

namespace Erdos1160

open Subgroup

/-- Transporting by a group isomorphism maps Frattini subgroups onto one another. -/
theorem frattini_map_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (frattini A).map e.toMonoidHom = frattini B := by
  apply le_antisymm
  · exact map_le_iff_le_comap.mpr (frattini_le_comap_frattini_of_surjective (φ := e.toMonoidHom) e.surjective)
  · intro y hy
    exact ⟨e.symm y, frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective hy,
      e.apply_symm_apply y⟩

/-- Isomorphic groups have Frattini subgroups of the same order. -/
theorem card_frattini_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (frattini A) = Nat.card (frattini B) := by
  rw [← frattini_map_mulEquiv e, card_map_of_injective e.injective]

/-- Glue the Frattini subgroup of a displacement group to its image in a
normalizer with a specified map to the dihedral quotient. -/
abbrev dihedralDisplacementGluing {A T : Type*} [Group A] [Group T]
    (φ : DihedralGroup 3 →* MulAut A) (p : T →* DihedralGroup 3)
    (j : frattini A →* T) :=
  (A ⋊[φ.comp p] T) ⧸ normalClosure
    (Set.range fun x : frattini A => (⟨(x : A)⁻¹, j x⟩ : A ⋊[φ.comp p] T))

/-- Conjugate displacement actions give isomorphic gluings after
transporting the gluing map on the Frattini subgroup. -/
theorem exists_dihedralDisplacementGluing_equiv_of_action_conjugate
    {A T : Type*} [Group A] [Group T] {φ ψ : DihedralGroup 3 →* MulAut A} {e : MulAut A}
    (p : T →* DihedralGroup 3) (j : frattini A →* p.ker)
    (h : ∀ g x, e (φ g x) = ψ g (e x)) :
    ∃ j' : frattini A →* p.ker,
      Nonempty (dihedralDisplacementGluing φ p (p.ker.subtype.comp j) ≃*
        dihedralDisplacementGluing ψ p (p.ker.subtype.comp j')) := by
  let v := (e.subgroupMap (frattini A)).trans (MulEquiv.subgroupCongr (frattini_map_mulEquiv e))
  let j' := j.comp v.symm.toMonoidHom
  let u := SemidirectProduct.congr (φ₁ := φ.comp p) (φ₂ := ψ.comp p) e (MulEquiv.refl T)
    (fun t => MulEquiv.ext (h (p t)))
  let C := Set.range fun x : frattini A => (⟨(x : A)⁻¹, (j x : T)⟩ : A ⋊[φ.comp p] T)
  let C' := Set.range fun x : frattini A => (⟨(x : A)⁻¹, (j' x : T)⟩ : A ⋊[ψ.comp p] T)
  have he (x : frattini A) : u ⟨(x : A)⁻¹, (j x : T)⟩ =
      ⟨((v x : frattini A) : A)⁻¹, (j' (v x) : T)⟩ := by
    apply SemidirectProduct.ext
    · exact map_inv e (x : A)
    · change (j x : T) = (j (v.symm (v x)) : T)
      rw [v.symm_apply_apply]
  have hu : u '' C = C' := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨v x, (he x).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := v.surjective y
      exact ⟨_, ⟨x, rfl⟩, he x⟩
  have hmap : (normalClosure C).map u.toMonoidHom = normalClosure C' := by
    rw [Subgroup.map_normalClosure _ _ u.surjective, show u.toMonoidHom '' C = u '' C from rfl, hu]
  exact ⟨j', ⟨QuotientGroup.congr _ _ u hmap⟩⟩

/-- If the Frattini subgroup has order at most two, there are at most as
many gluing maps as there are elements in the normalizer. -/
theorem card_frattini_gluing_homs_le {A T : Type*} [Group A] [Group T] [Finite A] [Finite T]
    (hA : Nat.card (frattini A) ≤ 2) :
    Nat.card (frattini A →* T) ≤ Nat.card T := by
  have hpos : 0 < Nat.card (frattini A) := Nat.card_pos
  have hcard : Nat.card (frattini A) = 2 ^ 0 ∨ Nat.card (frattini A) = 2 ^ 1 := by
    simp only [pow_zero, pow_one]
    omega
  have hr : Group.rank (frattini A) ≤ 1 := by
    rcases hcard with h | h
    · exact (rank_le_of_card_two_pow (frattini A) h).trans (by decide)
    · exact rank_le_of_card_two_pow (frattini A) h
  exact (card_monoidHom_le_card_pow_rank (frattini A) T).trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right Nat.card_pos hr)

/-- A surjection onto the dihedral quotient has kernel order `2 ^ h`
when its domain has order `6 * 2 ^ h`. -/
theorem card_dihedral_quotient_ker {T : Type*} [Group T] [Finite T]
    (p : T →* DihedralGroup 3) (hp : Function.Surjective p) {h : ℕ}
    (hT : Nat.card T = 6 * 2 ^ h) : Nat.card p.ker = 2 ^ h := by
  have hc := Subgroup.card_ker_mul_card_range p
  rw [MonoidHom.range_eq_top.mpr hp, Nat.card_congr topEquiv.toEquiv, DihedralGroup.nat_card,
    hT] at hc
  omega

/-- The number of gluing maps into the binary kernel is bounded by its
order raised to the rank of the source Frattini subgroup. -/
theorem card_frattini_gluing_ker_homs_le {A T : Type*} [Group A] [Group T] [Finite A] [Finite T]
    (p : T →* DihedralGroup 3) (hp : Function.Surjective p) {h : ℕ}
    (hT : Nat.card T = 6 * 2 ^ h) :
    Nat.card (frattini A →* p.ker) ≤ (2 ^ h) ^ Group.rank (frattini A) := by
  rw [← card_dihedral_quotient_ker p hp hT]
  exact card_monoidHom_le_card_pow_rank (frattini A) p.ker

end Erdos1160

namespace GroupExtension.DihedralLifts

open Subgroup Erdos1160

variable {N G A T : Type*} [Group N] [Group G] [Group A] [Group T]
variable {S : GroupExtension N G (DihedralGroup 3)}

/-- Inclusion identifies the displacement subgroup of the binary kernel
with its image in the dihedral extension. -/
noncomputable def displacementSubgroupEquivImage (d : S.DihedralLifts) :
    Erdos1160.displacementSubgroup (S.conjAct d.rotation) ≃* d.rotationDisplacementImage :=
  (Erdos1160.displacementSubgroup (S.conjAct d.rotation)).equivMapOfInjective S.inl S.inl_injective

/-- The marked normalizer and displacement group determine the extension
up to a dihedral action and a single gluing map from the intrinsic
Frattini subgroup into the kernel of the marked quotient. -/
theorem exists_dihedralDisplacementGluing_ker_rotation [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x)
    (eM : d.rotationDisplacementImage ≃* A) (eT : d.rotationNormalizer ≃* T)
    (p : T →* DihedralGroup 3)
    (hp : p.comp eT.toMonoidHom = S.rightHom.comp d.rotationNormalizer.subtype) :
    ∃ (φ : DihedralGroup 3 →* MulAut A) (j : frattini A →* p.ker),
      Function.Injective j ∧
        φ (DihedralGroup.r 1) = (MulAut.congr (d.displacementSubgroupEquivImage.trans eM))
          (displacementSubgroupAction (S.conjAct d.rotation)) ∧
        Nonempty (G ≃* dihedralDisplacementGluing φ p (p.ker.subtype.comp j)) := by
  let M := d.rotationDisplacementImage
  have hΦ : d.rotationNormalizer.subgroupOf M = frattini M := by
    rw [d.rotationNormalizer_subgroupOf_displacementImage_eq hN hfix]
    exact frattini_map_mulEquiv d.displacementSubgroupEquivImage
  have hpre (x : M) : eM x ∈ frattini A ↔ (x : G) ∈ d.rotationNormalizer := by
    rw [← frattini_map_mulEquiv eM, ← hΦ]
    constructor
    · rintro ⟨y, hy, he⟩
      exact eM.injective he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  let j₀ : frattini A →* d.rotationNormalizer :=
    { toFun := fun x => ⟨eM.symm x, (hpre (eM.symm x)).mp (by
        rw [eM.apply_symm_apply]
        exact x.property)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  let j := eT.toMonoidHom.comp j₀
  have hj : Function.Injective j := by
    intro x y h
    have he := congrArg (fun z : d.rotationNormalizer => (z : G)) (eT.injective h)
    exact Subtype.ext (eM.symm.injective (Subtype.ext he))
  obtain ⟨φ₀, hφ₀⟩ := d.exists_dihedral_action_on_rotationDisplacementImage hN hfix
  let φ := (MulAut.congr eM).toMonoidHom.comp φ₀
  have hact (x : d.rotationNormalizer) :
      (d.rotationNormalizerAction x).trans eM = eM.trans ((φ.comp p) (eT x)) := by
    have he := DFunLike.congr_fun hp x
    have ha := DFunLike.congr_fun hφ₀ x
    apply MulEquiv.ext
    intro y
    change eM (d.rotationNormalizerAction x y) =
      eM (φ₀ (p (eT x)) (eM.symm (eM y)))
    rw [eM.symm_apply_apply]
    exact congrArg (fun a : MulAut M => eM (a y)) (ha.symm.trans (congrArg φ₀ he).symm)
  let u := SemidirectProduct.congr eM eT hact
  let f := d.rotationDisplacementProduct.comp u.symm.toMonoidHom
  have hf : Function.Surjective f := (d.rotationDisplacementProduct_surjective hN hfix).comp
    u.symm.surjective
  let C := Set.range fun x : frattini A => (⟨(x : A)⁻¹, j x⟩ : A ⋊[φ.comp p] T)
  have hk : normalClosure C = f.ker := by
    apply le_antisymm
    · apply normalClosure_le_normal
      rintro _ ⟨x, rfl⟩
      apply MonoidHom.mem_ker.mpr
      change (eM.symm ((x : A)⁻¹) : G) * (eT.symm (eT (j₀ x)) : G) = 1
      rw [eT.symm_apply_apply, map_inv]
      change (eM.symm (x : A) : G)⁻¹ * (eM.symm (x : A) : G) = 1
      exact inv_mul_cancel _
    · intro x hx
      have he : (eM.symm x.left : G) * (eT.symm x.right : G) = 1 := hx
      have he' : (eM.symm x.left⁻¹ : G) = (eT.symm x.right : G) := by
        rw [map_inv]
        exact (inv_eq_of_mul_eq_one_right he)
      have hm : x.left⁻¹ ∈ frattini A := by
        have h : (eM.symm x.left⁻¹ : G) ∈ d.rotationNormalizer := he'.symm ▸ (eT.symm x.right).property
        simpa only [eM.apply_symm_apply] using (hpre (eM.symm x.left⁻¹)).mpr h
      apply subset_normalClosure
      refine ⟨⟨x.left⁻¹, hm⟩, SemidirectProduct.ext (inv_inv _) ?_⟩
      change eT (j₀ ⟨x.left⁻¹, hm⟩) = x.right
      apply eT.symm.injective
      rw [eT.symm_apply_apply]
      exact Subtype.ext he'
  have hjker (x : frattini A) : j x ∈ p.ker := by
    apply MonoidHom.mem_ker.mpr
    change p (eT (j₀ x)) = 1
    have he := DFunLike.congr_fun hp (j₀ x)
    change p (eT (j₀ x)) = S.rightHom (j₀ x) at he
    rw [he]
    change S.rightHom (eM.symm (x : A) : G) = 1
    obtain ⟨y, _, hy⟩ := (eM.symm (x : A)).property
    rw [← hy, S.rightHom_inl]
  let jK := j.codRestrict p.ker hjker
  have hjK : Function.Injective jK := fun _ _ he => hj (congrArg (fun t : p.ker => (t : T)) he)
  let r : d.rotationNormalizer := ⟨d.rotation, le_normalizer (mem_zpowers _)⟩
  have hr : φ₀ (DihedralGroup.r 1) = d.rotationNormalizerAction r := by
    have he := DFunLike.congr_fun hφ₀ r
    change φ₀ (S.rightHom d.rotation) = d.rotationNormalizerAction r at he
    rwa [d.rightHom_rotation] at he
  have hrot : φ (DihedralGroup.r 1) = (MulAut.congr (d.displacementSubgroupEquivImage.trans eM))
      (displacementSubgroupAction (S.conjAct d.rotation)) := by
    let e := d.displacementSubgroupEquivImage.trans eM
    apply MulEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change eM (φ₀ (DihedralGroup.r 1) (eM.symm (eM (d.displacementSubgroupEquivImage y)))) =
      e (displacementSubgroupAction (S.conjAct d.rotation) (e.symm (e y)))
    rw [e.symm_apply_apply, eM.symm_apply_apply, hr]
    change eM (d.rotationNormalizerAction r (d.displacementSubgroupEquivImage y)) =
      eM (d.displacementSubgroupEquivImage (displacementSubgroupAction (S.conjAct d.rotation) y))
    apply congrArg eM
    apply Subtype.ext
    change d.rotation * S.inl (y : N) * d.rotation⁻¹ =
      S.inl (displacementSubgroupAction (S.conjAct d.rotation) y : N)
    rw [coe_displacementSubgroupAction_apply, S.inl_conjAct_comm]
  exact ⟨φ, jK, hjK, hrot, ⟨((QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)).symm⟩⟩

/-- In a reconstruction from the kernel-valued gluing map, the rotation
action has the same order as the action on the original displacements. -/
theorem exists_dihedralDisplacementGluing_ker_faithful [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x)
    (eM : d.rotationDisplacementImage ≃* A) (eT : d.rotationNormalizer ≃* T)
    (p : T →* DihedralGroup 3)
    (hp : p.comp eT.toMonoidHom = S.rightHom.comp d.rotationNormalizer.subtype) :
    ∃ (φ : DihedralGroup 3 →* MulAut A) (j : frattini A →* p.ker),
      orderOf (φ (DihedralGroup.r 1)) =
        orderOf (displacementSubgroupAction (S.conjAct d.rotation)) ∧
      Nonempty (G ≃* dihedralDisplacementGluing φ p (p.ker.subtype.comp j)) := by
  obtain ⟨φ, j, _, hrot, hG⟩ := d.exists_dihedralDisplacementGluing_ker_rotation hN hfix eM eT p hp
  refine ⟨φ, j, ?_, hG⟩
  rw [hrot]
  exact orderOf_injective (MulAut.congr (d.displacementSubgroupEquivImage.trans eM)).toMonoidHom
    (MulAut.congr (d.displacementSubgroupEquivImage.trans eM)).injective _

/-- The marked normalizer and displacement group determine the extension
up to a dihedral action and a gluing map into the kernel of the marked quotient. -/
theorem exists_dihedralDisplacementGluing_ker [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x)
    (eM : d.rotationDisplacementImage ≃* A) (eT : d.rotationNormalizer ≃* T)
    (p : T →* DihedralGroup 3)
    (hp : p.comp eT.toMonoidHom = S.rightHom.comp d.rotationNormalizer.subtype) :
    ∃ (φ : DihedralGroup 3 →* MulAut A) (j : frattini A →* p.ker),
      Function.Injective j ∧ Nonempty (G ≃* dihedralDisplacementGluing φ p (p.ker.subtype.comp j)) := by
  obtain ⟨φ, j, hj, _, hG⟩ := d.exists_dihedralDisplacementGluing_ker_rotation hN hfix eM eT p hp
  exact ⟨φ, j, hj, hG⟩

/-- The marked normalizer and displacement group determine the extension
up to a dihedral action and a single gluing map from the intrinsic
Frattini subgroup. -/
theorem exists_dihedralDisplacementGluing [Finite N] (d : S.DihedralLifts)
    (hN : IsPGroup 2 N) (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x)
    (eM : d.rotationDisplacementImage ≃* A) (eT : d.rotationNormalizer ≃* T)
    (p : T →* DihedralGroup 3)
    (hp : p.comp eT.toMonoidHom = S.rightHom.comp d.rotationNormalizer.subtype) :
    ∃ (φ : DihedralGroup 3 →* MulAut A) (j : frattini A →* T),
      Function.Injective j ∧ Nonempty (G ≃* dihedralDisplacementGluing φ p j) := by
  obtain ⟨φ, j, hj, hG⟩ := d.exists_dihedralDisplacementGluing_ker hN hfix eM eT p hp
  exact ⟨φ, p.ker.subtype.comp j, p.ker.subtype_injective.comp hj, hG⟩

end GroupExtension.DihedralLifts

/-- info: 'Erdos1160.frattini_map_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_map_mulEquiv

/-- info: 'Erdos1160.card_frattini_gluing_homs_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_gluing_homs_le

/-- info: 'GroupExtension.DihedralLifts.exists_dihedralDisplacementGluing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.exists_dihedralDisplacementGluing

/-- info: 'Erdos1160.card_dihedral_quotient_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_dihedral_quotient_ker

/-- info: 'Erdos1160.card_frattini_gluing_ker_homs_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_gluing_ker_homs_le

/-- info: 'GroupExtension.DihedralLifts.exists_dihedralDisplacementGluing_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.exists_dihedralDisplacementGluing_ker

/-- info: 'Erdos1160.exists_dihedralDisplacementGluing_equiv_of_action_conjugate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_dihedralDisplacementGluing_equiv_of_action_conjugate

/-- info: 'GroupExtension.DihedralLifts.exists_dihedralDisplacementGluing_ker_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.exists_dihedralDisplacementGluing_ker_rotation

/-- info: 'GroupExtension.DihedralLifts.exists_dihedralDisplacementGluing_ker_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.exists_dihedralDisplacementGluing_ker_faithful
