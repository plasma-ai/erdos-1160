module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.GroupExtensionRank
import Mathlib.GroupTheory.Sylow

/-! # Factoring a finite group extension through a characteristic kernel subgroup -/

public section

namespace Erdos1160

/-- The two resulting extensions retain the fixed end groups and have a common intermediate quotient. -/
theorem exists_extensions_of_characteristic_kernel {N Q : Type} [Group N] [Finite N] [Group Q]
    [Finite Q] {E : FiniteGrp.{0}} (S : GroupExtension N E Q) (P : Subgroup N)
    [P.Characteristic] :
    ∃ U : FiniteGrp.{0}, Nat.card U=Nat.card (N ⧸ P)*Nat.card Q ∧ Group.rank U≤Group.rank E ∧
      Nonempty (GroupExtension (N ⧸ P) U Q) ∧ Nonempty (GroupExtension P E U) := by
  classical
  let K := P.map S.inl
  let : K.Normal := ⟨fun _ hx x => by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [← S.inl_conjAct_comm]
    exact Subgroup.mem_map_of_mem S.inl ((Subgroup.characteristic_iff_le_comap.mp inferInstance (S.conjAct x)) hz)⟩
  let U := FiniteGrp.of (E ⧸ K)
  let q := QuotientGroup.mk' K
  let f := q.comp S.inl
  have hf : f.ker=P := by
    ext z
    change (S.inl z : E ⧸ K)=1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun ⟨x,hx,he⟩ => S.inl_injective he ▸ hx,Subgroup.mem_map_of_mem S.inl⟩
  let e := (QuotientGroup.quotientMulEquivOfEq hf.symm).trans (QuotientGroup.quotientKerEquivRange f)
  let j := f.range.subtype.comp e.toMonoidHom
  have hK : K≤S.rightHom.ker := by rintro _ ⟨z,_,rfl⟩; exact S.rightHom_inl z
  let r := QuotientGroup.lift K S.rightHom hK
  have hker : f.range = r.ker := by
    ext x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective K x
    constructor
    · rintro ⟨z,hz⟩
      change r (q y) = 1
      exact (congrArg r hz).symm.trans (S.rightHom_inl z)
    · intro hy
      have hmem : y ∈ S.rightHom.ker := hy
      have h : y ∈ S.inl.range := S.range_inl_eq_ker_rightHom.symm ▸ hmem
      obtain ⟨z,rfl⟩ := h
      exact ⟨z,rfl⟩
  let T : GroupExtension (N ⧸ P) U Q := {
    inl := j
    rightHom := r
    inl_injective := f.range.subtype_injective.comp e.injective
    range_inl_eq_ker_rightHom := by
      change (f.range.subtype.comp e.toMonoidHom).range=r.ker
      apply Eq.trans _ hker
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact (e z).property
      · intro hy
        let z : f.range := ⟨y,hy⟩
        exact ⟨e.symm z,congrArg Subtype.val (e.apply_symm_apply z)⟩
    rightHom_surjective := fun x => by obtain ⟨y,hy⟩ := S.rightHom_surjective x; exact ⟨q y,hy⟩ }
  exact ⟨U,(Nat.card_congr T.normalizedSection.coordinateEquiv).symm.trans (Nat.card_prod ..),
    Group.rank_le_of_surjective q (QuotientGroup.mk'_surjective K),⟨T⟩,
    ⟨changeKernel (P.equivMapOfInjective S.inl S.inl_injective) (extensionOfQuotient K (MulEquiv.refl U))⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_extensions_of_characteristic_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_extensions_of_characteristic_kernel
