module

public import Erdos1160.SelfCentralizingBinaryCore
public import Erdos1160.RadicalFreeSocle
import Erdos1160.GroupExtensionKernelCount
import all Erdos1160.RankFiveNonabelianFrattiniCount

/-! # Detecting a binary core centralizer by a second quotient action -/

@[expose] public section

namespace Erdos1160

/-- The image in the canonical quotient of the centralizer of the binary core. -/
def binaryCoreCentralizerImage {G : Type} [Group G] (P : Sylow 2 G) : Subgroup (G ⧸ P.normalCore) :=
  (Subgroup.centralizer (P.normalCore : Set G)).map (QuotientGroup.mk' P.normalCore)

private theorem exists_binary_core_outer_kernel {G : Type} [Group G] (P : Sylow 2 G) :
    ∃ φ : (G ⧸ P.normalCore) →* (MulAut P.normalCore ⧸ (MulAut.conj (G := P.normalCore)).range),
      φ.ker = binaryCoreCentralizerImage P := by
  let K := P.normalCore
  let S := extensionOfQuotient K (MulEquiv.refl _)
  obtain ⟨φ, hφ⟩ := exists_extension_outer_action S
  refine ⟨φ, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨g,rfl⟩ := S.rightHom_surjective x
    have he := (MonoidHom.mem_ker.mp hx).symm.trans (hφ g)
    obtain ⟨y,hy,hfix⟩ := exists_lift_with_outer_action S g 1 (by simpa only [map_one] using he)
    refine ⟨y, Subgroup.mem_centralizer_iff.mpr ?_, hy⟩
    intro n hn
    have h := S.inl_conjAct_comm (e := y) (n := ⟨n,hn⟩)
    rw [hfix] at h
    change n = y * n * y⁻¹ at h
    exact (mul_inv_eq_iff_eq_mul.mp h.symm).symm
  · rintro _ ⟨y,hy,rfl⟩
    have hfix : S.conjAct y = 1 := by
      apply MulEquiv.ext
      intro n
      apply S.inl_injective
      rw [S.inl_conjAct_comm]
      change y * n.val * y⁻¹ = n.val
      exact mul_inv_eq_iff_eq_mul.mpr ((Subgroup.mem_centralizer_iff.mp hy n n.property).symm)
    apply MonoidHom.mem_ker.mpr
    change φ (S.rightHom y) = 1
    rw [hφ,hfix,map_one]

instance binaryCoreCentralizerImage_normal {G : Type} [Group G] (P : Sylow 2 G) :
    (binaryCoreCentralizerImage P).Normal := by
  obtain ⟨φ,hφ⟩ := exists_binary_core_outer_kernel P
  rw [← hφ]
  infer_instance

/-- Any supplementary quotient action that detects the centralizer image can be combined with the binary Frattini action. -/
theorem exists_faithful_binary_core_product_action {G H : Type} [Group G] [Finite G] [Group H]
    (P : Sylow 2 G) (f : (G ⧸ P.normalCore) →* H)
    (h : binaryCoreCentralizerImage P ⊓ f.ker = ⊥) :
    ∃ F : (G ⧸ P.normalCore) →* MulAut (Multiplicative (Fin (Group.rank P.normalCore) → ZMod 2)) × H,
      Function.Injective F := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := P.normalCore
  have hP : IsPGroup 2 K := P.isPGroup'.to_le P.normalCore_le
  obtain ⟨φ,hφ⟩ := exists_binary_core_outer_kernel P
  let ψ := outerFrattiniAction K hP
  let u := (ψ.comp φ).prod f
  let j : u.ker →* ψ.ker := (φ.comp u.ker.subtype).codRestrict ψ.ker (fun x =>
    congrArg Prod.fst (MonoidHom.mem_ker.mp x.property))
  have hj : Function.Injective j := by
    apply (MonoidHom.ker_eq_bot_iff j).mp
    apply le_bot_iff.mp
    intro x hx
    have hxφ : x.val ∈ φ.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have hxf : x.val ∈ f.ker := congrArg Prod.snd (MonoidHom.mem_ker.mp x.property)
    have hx1 : x.val ∈ (⊥ : Subgroup _) := h ▸ (show x.val ∈ binaryCoreCentralizerImage P ⊓ f.ker from ⟨hφ ▸ hxφ,hxf⟩)
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hx1))
  have hker : IsPGroup 2 u.ker := (isPGroup_ker_outerFrattiniAction hP).of_injective j hj
  have hu := (MonoidHom.ker_eq_bot_iff u).mp (normal_pgroup_eq_bot_sylowCore_quotient P u.ker hker)
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let k := (MulAut.congr e).prodCongr (MulEquiv.refl H)
  exact ⟨k.toMonoidHom.comp u,k.injective.comp hu⟩

/-- A centerless centralizer image is detected by permutation of its elements. -/
theorem exists_faithful_binary_core_centerless_action {G : Type} [Group G] [Finite G]
    (P : Sylow 2 G) (hZ : Subgroup.center (binaryCoreCentralizerImage P) = ⊥) :
    ∃ F : (G ⧸ P.normalCore) →* MulAut (Multiplicative (Fin (Group.rank P.normalCore) → ZMod 2)) ×
        Equiv.Perm (Fin (Nat.card (binaryCoreCentralizerImage P))), Function.Injective F := by
  classical
  let W := binaryCoreCentralizerImage P
  let e := Finite.equivFin W
  let c := MulAut.conjNormal (H := W)
  let k : MulAut W →* Equiv.Perm (Fin (Nat.card W)) := e.permCongrHom.toMonoidHom.comp (MulAut.toPerm W)
  have hk : Function.Injective k := e.permCongrHom.injective.comp (fun a b h =>
    MulEquiv.ext (fun z => congrArg (fun v : Equiv.Perm W => v z) h))
  apply exists_faithful_binary_core_product_action P (k.comp c)
  apply le_bot_iff.mp
  rintro x ⟨hx,hy⟩
  have hc : x ∈ c.ker := hk ((MonoidHom.mem_ker.mp hy).trans (map_one k).symm)
  rw [show c.ker = Subgroup.centralizer (W : Set _) from conjNormal_ker_eq_centralizer W] at hc
  have hz : (⟨x,hx⟩ : W) ∈ Subgroup.center W := Subgroup.mem_center_iff.mpr (fun y =>
    Subtype.ext (Subgroup.mem_centralizer_iff.mp hc y y.property))
  change Subgroup.center W = ⊥ at hZ
  rw [hZ] at hz
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hz))

end Erdos1160

/-- info: 'Erdos1160.exists_faithful_binary_core_centerless_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_faithful_binary_core_centerless_action
