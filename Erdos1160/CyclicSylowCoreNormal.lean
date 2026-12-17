module

public import Erdos1160.SolvableOddCoreQuotient

/-!
# Normal Sylow subgroups with cyclic self-centralizing cores
-/

@[expose] public section

namespace Erdos1160

/-- A Sylow subgroup is normal if its core is cyclic and contains its centralizer. -/
theorem sylow_normal_of_isCyclic_normalCore_of_centralizer_le
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hcyc : IsCyclic P.normalCore)
    (hc : Subgroup.centralizer (P.normalCore : Set G) ≤ P.normalCore) :
    P.toSubgroup.Normal := by
  let R := P.normalCore
  let : IsCyclic R := hcyc
  have hcentral : Subgroup.centralizer (R : Set G) = R :=
    le_antisymm hc (Subgroup.le_centralizer R)
  obtain ⟨f, hf⟩ := exists_quotient_injective_mulAut_of_selfCentralizing R hcentral
  let e := IsCyclic.mulAutMulEquiv R
  let g := e.toMonoidHom.comp f
  have hg : Function.Injective g := e.injective.comp hf
  let : CommGroup (G ⧸ R) := g.commGroupOfInjective hg
  let π := QuotientGroup.mk' R
  have hmap : P.toSubgroup.map π = ⊥ :=
    normal_pgroup_eq_bot_sylowCore_quotient P _ (P.isPGroup'.map π)
  have hle : P.toSubgroup ≤ R := by
    simpa only [π, QuotientGroup.ker_mk'] using (P.toSubgroup.map_eq_bot_iff.mp hmap)
  have hEq : P.toSubgroup = R := le_antisymm hle P.normalCore_le
  exact hEq.symm ▸ (inferInstance : R.Normal)

end Erdos1160

/-- info: 'Erdos1160.sylow_normal_of_isCyclic_normalCore_of_centralizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_normal_of_isCyclic_normalCore_of_centralizer_le
