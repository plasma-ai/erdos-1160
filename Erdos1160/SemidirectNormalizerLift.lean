module

public import Erdos1160.PSubgroupLift
public import Erdos1160.SemidirectExtensionSection
import Mathlib.Tactic.Group

/-!
# Normalizing lifts in a semidirect quotient

Conjugacy inside the preimage of the normal factor allows every quotient
element to be lifted to the normalizer of a chosen lifted normal factor.
Choosing lifts of the complement inside this normalizer gives the
semidirect section.
-/

@[expose] public section

namespace GroupExtension

/-- A subgroup projecting onto the quotient, together with the kernel,
gives a product expression for every element of the extension. -/
theorem exists_mul_inl_of_surjective_rightHom_subgroup {N E Q : Type*}
    [Group N] [Group E] [Group Q] (S : GroupExtension N E Q) (K : Subgroup E)
    (hK : Function.Surjective (S.rightHom.comp K.subtype)) (e : E) :
    ∃ n : N, ∃ k : K, e = S.inl n * (k : E) := by
  obtain ⟨k, hk⟩ := hK (S.rightHom e)
  change S.rightHom (k : E) = S.rightHom e at hk
  have hm : e * (k : E)⁻¹ ∈ S.rightHom.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, hk, mul_inv_cancel]
  rw [← S.range_inl_eq_ker_rightHom, MonoidHom.mem_range] at hm
  obtain ⟨n, hn⟩ := hm
  exact ⟨n, k, by rw [hn, mul_assoc, inv_mul_cancel, mul_one]⟩

variable {N E H T : Type*} [Group N] [Group E] [Group H] [Group T]
variable {φ : T →* MulAut H} {S : GroupExtension N E (H ⋊[φ] T)}

/-- If conjugate lifted normal factors are conjugate already over the
normal factor, their normalizer maps onto the whole quotient. -/
theorem surjective_rightHom_normalizer_of_conjugate_lift (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = SemidirectProduct.inl h)
    (hconj : ∀ e : E, ∃ a : E,
      S.rightHom a ∈ (SemidirectProduct.inl (φ := φ)).range ∧
        α.range.map (MulAut.conj a).toMonoidHom = α.range.map (MulAut.conj e).toMonoidHom) :
    Function.Surjective (S.rightHom.comp (Subgroup.normalizer (α.range : Set E)).subtype) := by
  intro q
  obtain ⟨e, he⟩ := S.rightHom_surjective q
  obtain ⟨a, ha, hac⟩ := hconj e
  obtain ⟨h, hh⟩ := MonoidHom.mem_range.mp ha
  let K := Subgroup.normalizer (α.range : Set E)
  have han : a⁻¹ * e ∈ K := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    apply Subgroup.map_injective (f := (MulAut.conj a).toMonoidHom) (MulAut.conj a).injective
    rw [Subgroup.map_map]
    have hcomp : (MulAut.conj a).toMonoidHom.comp (MulAut.conj (a⁻¹ * e)).toMonoidHom =
        (MulAut.conj e).toMonoidHom := by
      ext x
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    exact (congrArg (fun f : E →* E => α.range.map f) hcomp).trans hac.symm
  have hαn : α h ∈ K := α.range.le_normalizer (MonoidHom.mem_range.mpr ⟨h, rfl⟩)
  refine ⟨⟨α h * (a⁻¹ * e), K.mul_mem hαn han⟩, ?_⟩
  change S.rightHom (α h * (a⁻¹ * e)) = q
  rw [map_mul, map_mul, map_inv, hα, hh, ← mul_assoc, mul_inv_cancel, one_mul, he]

/-- Normalizing lifts of the complement can be chosen in a subgroup
whose image contains the complement. -/
theorem exists_semidirectSection_of_complement_le_map (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = SemidirectProduct.inl h) (L : Subgroup E)
    (hLN : L ≤ Subgroup.normalizer (α.range : Set E))
    (hL : (SemidirectProduct.inr (φ := φ)).range ≤ L.map S.rightHom) :
    ∃ D : S.SemidirectSection, D.normalLift = α ∧ ∀ t, D.complementLift t ∈ L := by
  classical
  have hex (t : T) : ∃ v : L, S.rightHom (v : E) = SemidirectProduct.inr t := by
    obtain ⟨v, hv, ht⟩ := Subgroup.mem_map.mp (hL (MonoidHom.mem_range.mpr ⟨t, rfl⟩))
    exact ⟨⟨v, hv⟩, ht⟩
  let v (t : T) : L := if t = 1 then 1 else (hex t).choose
  have hv (t : T) : S.rightHom (v t : E) = SemidirectProduct.inr t := by
    by_cases h : t = 1
    · simp [v, h]
    · simpa [v, h] using (hex t).choose_spec
  have hcomm (t : T) (h : H) :
      (v t : E) * α h = α (φ t h) * (v t : E) := by
    have hc : (v t : E) * α h * (v t : E)⁻¹ ∈ α.range :=
      (Subgroup.mem_normalizer_iff.mp (hLN (v t).property) _).mp
        (MonoidHom.mem_range.mpr ⟨h, rfl⟩)
    obtain ⟨k, hk⟩ := MonoidHom.mem_range.mp hc
    have hkh : k = φ t h := by
      apply SemidirectProduct.inl_injective (φ := φ)
      have hmap := congrArg S.rightHom hk
      rw [hα, map_mul, map_mul, map_inv, hv, hα, ← map_inv,
        ← SemidirectProduct.inl_aut] at hmap
      exact hmap
    rw [hkh] at hk
    exact mul_inv_eq_iff_eq_mul.mp hk.symm
  let D : S.SemidirectSection :=
    { normalLift := α
      normalLift_rightHom := hα
      complementLift := fun t => (v t : E)
      complementLift_rightHom := hv
      complementLift_one := by simp [v]
      commute := hcomm }
  exact ⟨D, rfl, fun t => (v t).property⟩

/-- Surjectivity of the normalizer gives a semidirect section extending
the chosen homomorphic lift of the normal factor. -/
theorem exists_semidirectSection_of_surjective_normalizer (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = SemidirectProduct.inl h)
    (hs : Function.Surjective (S.rightHom.comp (Subgroup.normalizer (α.range : Set E)).subtype)) :
    ∃ D : S.SemidirectSection, D.normalLift = α := by
  let K := Subgroup.normalizer (α.range : Set E)
  have htop : K.map S.rightHom = ⊤ := by
    rw [← K.range_subtype, ← MonoidHom.range_comp, MonoidHom.range_eq_top]
    exact hs
  obtain ⟨D, hD, _⟩ := exists_semidirectSection_of_complement_le_map α hα K le_rfl
    (by rw [htop]; exact le_top)
  exact ⟨D, hD⟩

/-- If the complement is a p-group, all of its lifts can be chosen in
one p-subgroup of the normalizer. -/
theorem exists_semidirectSection_with_complementLift_in_pSubgroup [Finite E] {p : ℕ}
    [Fact p.Prime] (hT : IsPGroup p T) (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = SemidirectProduct.inl h)
    (hs : Function.Surjective (S.rightHom.comp (Subgroup.normalizer (α.range : Set E)).subtype)) :
    ∃ L : Subgroup E, IsPGroup p L ∧ L ≤ Subgroup.normalizer (α.range : Set E) ∧
      L.map S.rightHom = (SemidirectProduct.inr (φ := φ)).range ∧
      ∃ D : S.SemidirectSection, D.normalLift = α ∧ ∀ t, D.complementLift t ∈ L := by
  let K := Subgroup.normalizer (α.range : Set E)
  let f := S.rightHom.comp K.subtype
  let M := (SemidirectProduct.inr (φ := φ)).range
  have hM : IsPGroup p M := hT.of_surjective
    (SemidirectProduct.inr (φ := φ)).rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  obtain ⟨P, hP, hmap⟩ := Erdos1160.exists_pSubgroup_map_eq_of_surjective f hs M hM
  let L := P.map K.subtype
  have hL : L.map S.rightHom = M := by
    rw [show L = P.map K.subtype from rfl, Subgroup.map_map]
    exact hmap
  have hLN : L ≤ K := by
    intro e he
    obtain ⟨k, _, rfl⟩ := Subgroup.mem_map.mp he
    exact k.property
  exact ⟨L, hP.map _, hLN, hL, exists_semidirectSection_of_complement_le_map α hα L hLN hL.ge⟩

end GroupExtension

/-- info: 'GroupExtension.surjective_rightHom_normalizer_of_conjugate_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.surjective_rightHom_normalizer_of_conjugate_lift

/-- info: 'GroupExtension.exists_semidirectSection_of_surjective_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.exists_semidirectSection_of_surjective_normalizer

/-- info: 'GroupExtension.exists_semidirectSection_with_complementLift_in_pSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.exists_semidirectSection_with_complementLift_in_pSubgroup
