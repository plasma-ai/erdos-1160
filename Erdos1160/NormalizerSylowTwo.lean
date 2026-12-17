module

public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.Sylow

/-!
# Normalizing complement actions within an odd action normalizer
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

variable {G : Type*} [Group G]

/-- A chosen Sylow two-subgroup of the normalizer, viewed inside the
ambient group. -/
noncomputable def normalizerSylowTwo (H : Subgroup G) : Subgroup G :=
  ((default : Sylow 2 (Subgroup.normalizer (H : Set G))) : Subgroup (Subgroup.normalizer (H : Set G))).map (Subgroup.normalizer (H : Set G)).subtype

/-- The chosen subgroup is a 2-group. -/
theorem isPGroup_normalizerSylowTwo (H : Subgroup G) : IsPGroup 2 (normalizerSylowTwo H) :=
  (default : Sylow 2 (Subgroup.normalizer (H : Set G))).isPGroup'.map (Subgroup.normalizer (H : Set G)).subtype

private theorem exists_conj_le_normalizerSylowTwo [Finite G] (H K : Subgroup G)
    (hK : IsPGroup 2 K) (hle : K ≤ (Subgroup.normalizer (H : Set G))) :
    ∃ g : (Subgroup.normalizer (H : Set G)), K.map (MulAut.conj (g : G)).toMonoidHom ≤ normalizerSylowTwo H := by
  let V := (Subgroup.normalizer (H : Set G))
  have hK' : IsPGroup 2 (K.subgroupOf V) := hK.of_equiv (Subgroup.subgroupOfEquivOfLe hle).symm
  obtain ⟨P, hP⟩ := hK'.exists_le_sylow
  obtain ⟨g, hg⟩ := exists_smul_eq V P (default : Sylow 2 V)
  refine ⟨g, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  let u : V := ⟨k, hle hk⟩
  have hu : u ∈ (P : Subgroup V) := hP hk
  refine ⟨MulAut.conj g u, ?_, rfl⟩
  change MulAut.conj g u ∈ (default : Sylow 2 V).toSubgroup
  rw [← hg]
  change MulAut.conj g u ∈ ((g • P : Sylow 2 V) : Set V)
  rw [Sylow.coe_smul]
  exact Set.smul_mem_smul_set hu

/-- Changing the kernel identification conjugates the lift action. -/
theorem conjAct_changeKernel_eq {N E Q : Type} [Group N] [Group E] [Group Q]
    (e : MulAut N) (S : GroupExtension N E Q) (g : E) :
    (changeKernel e S).conjAct g = e⁻¹ * S.conjAct g * e := by
  ext x
  apply (changeKernel e S).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  change g * S.inl (e x) * g⁻¹ = S.inl (e ((e⁻¹ * S.conjAct g * e) x))
  simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.apply_symm_apply, GroupExtension.inl_conjAct_comm]

/-- A change of kernel identification puts all the complement lift
actions in a chosen Sylow subgroup and preserves the normal-factor image. -/
theorem exists_changeKernel_normalizerSylowTwo {N E Q H I : Type}
    [Group N] [Finite N] [Group E] [Group Q] [Group H]
    (S : GroupExtension N E Q) (α : H →* E) (K : Subgroup E) (l : I → E)
    (hK : IsPGroup 2 K) (hle : K ≤ Subgroup.normalizer (α.range : Set E)) (hl : ∀ i, l i ∈ K) :
    ∃ e : MulAut N,
      ((changeKernel e S).conjAct.comp α).range = (S.conjAct.comp α).range ∧
      ∀ i, (changeKernel e S).conjAct (l i) ∈ normalizerSylowTwo (S.conjAct.comp α).range := by
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let U := (S.conjAct.comp α).range
  let V := K.map S.conjAct
  have hV : V ≤ Subgroup.normalizer (U : Set (MulAut N)) := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    have hconj : (MulAut.conj (S.conjAct k)).toMonoidHom.comp S.conjAct =
        S.conjAct.comp (MulAut.conj k).toMonoidHom := by
      ext x
      simp [MulAut.conj_apply]
    dsimp only [U]
    rw [MonoidHom.range_comp, Subgroup.map_map]
    change α.range.map ((MulAut.conj (S.conjAct k)).toMonoidHom.comp S.conjAct) = _
    rw [hconj, ← Subgroup.map_map]
    rw [show α.range.map (MulAut.conj k).toMonoidHom = α.range from
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hle hk)]
  obtain ⟨g, hg⟩ := exists_conj_le_normalizerSylowTwo U V (hK.map S.conjAct) hV
  have hchange : (changeKernel (g : MulAut N)⁻¹ S).conjAct =
      (MulAut.conj (g : MulAut N)).toMonoidHom.comp S.conjAct := by
    ext x
    rw [conjAct_changeKernel_eq, inv_inv]
    rfl
  refine ⟨(g : MulAut N)⁻¹, ?_, ?_⟩
  · rw [hchange, MonoidHom.comp_assoc, MonoidHom.range_comp]
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mp g.property
  · intro i
    rw [hchange]
    exact hg (Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ (hl i)))

end Erdos1160

/-- info: 'Erdos1160.exists_changeKernel_normalizerSylowTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_changeKernel_normalizerSylowTwo
