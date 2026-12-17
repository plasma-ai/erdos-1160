module

public import Erdos1160.OuterFrattiniAction
public import Erdos1160.SolvableOddCoreQuotient
import Erdos1160.GroupExtensionKernelCount
import all Erdos1160.RankFiveNonabelianFrattiniCount

/-! # Faithful binary representations from a self-centralizing binary core -/

public section

namespace Erdos1160

/-- Conjugation on the Frattini quotient of a self-centralizing binary core detects the whole quotient. -/
theorem exists_faithful_binary_core_frattini_action {G : Type} [Group G] [Finite G]
    (P : Sylow 2 G) (hc : Subgroup.centralizer (P.normalCore : Set G) ≤ P.normalCore) :
    ∃ f : (G ⧸ P.normalCore) →* MulAut (Multiplicative (Fin (Group.rank P.normalCore) → ZMod 2)),
      Function.Injective f := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := P.normalCore
  have hp : IsPGroup 2 K := P.isPGroup'.to_le P.normalCore_le
  let S := extensionOfQuotient K (MulEquiv.refl _)
  obtain ⟨φ, hφ⟩ := exists_extension_outer_action S
  have hφinj : Function.Injective φ := by
    apply (MonoidHom.ker_eq_bot_iff φ).mp
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨g, rfl⟩ := S.rightHom_surjective x
    have he := (MonoidHom.mem_ker.mp hx).symm.trans (hφ g)
    obtain ⟨y, hy, hfix⟩ := exists_lift_with_outer_action S g 1 (by simpa only [map_one] using he)
    have hyK : y ∈ K := hc (Subgroup.mem_centralizer_iff.mpr (by
      intro n hn
      have h := S.inl_conjAct_comm (e := y) (n := ⟨n, hn⟩)
      rw [hfix] at h
      change n = y * n * y⁻¹ at h
      exact (mul_inv_eq_iff_eq_mul.mp h.symm).symm))
    exact Subgroup.mem_bot.mpr (hy.symm.trans ((QuotientGroup.eq_one_iff y).mpr hyK))
  let ψ := outerFrattiniAction K hp
  let f := ψ.comp φ
  let g : f.ker →* ψ.ker := (φ.comp f.ker.subtype).codRestrict ψ.ker (fun x => x.property)
  have hinj : Function.Injective g := fun x y h => Subtype.ext (hφinj (congrArg Subtype.val h))
  have hker : IsPGroup 2 f.ker := (isPGroup_ker_outerFrattiniAction hp).of_injective g hinj
  have hf := (MonoidHom.ker_eq_bot_iff f).mp (normal_pgroup_eq_bot_sylowCore_quotient P f.ker hker)
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  exact ⟨(MulAut.congr e).toMonoidHom.comp f, (MulAut.congr e).injective.comp hf⟩

end Erdos1160

/-- info: 'Erdos1160.exists_faithful_binary_core_frattini_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_faithful_binary_core_frattini_action
