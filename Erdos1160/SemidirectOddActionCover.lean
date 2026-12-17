module

public import Erdos1160.NormalizerSylowTwo
public import Erdos1160.SemidirectHallNormalizer
public import Erdos1160.SemidirectExtensionEstimate

/-!
# The extension estimate from an odd action cover
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct

private theorem complementLift_mem_normalizer {N E H T : Type*}
    [Group N] [Group E] [Group H] [Group T] {φ : T →* MulAut H}
    {S : GroupExtension N E (H ⋊[φ] T)} (D : S.SemidirectSection) (t : T) :
    D.complementLift t ∈ Subgroup.normalizer (D.normalLift.range : Set E) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hconj : ((MulAut.conj (D.complementLift t) : MulAut E) : E →* E).comp D.normalLift =
      D.normalLift.comp (φ t).toMonoidHom := by
    apply MonoidHom.ext
    intro h
    change D.complementLift t * D.normalLift h * (D.complementLift t)⁻¹ =
      D.normalLift (φ t h)
    exact mul_inv_eq_iff_eq_mul.mpr (D.commute t h)
  rw [← MonoidHom.range_comp, hconj, MonoidHom.range_comp,
    MonoidHom.range_eq_top.2 (φ t).surjective, Subgroup.map_top]

/-- For odd factors of order nine or fifteen, a conjugacy cover of the
odd actions that depends only on their image gives the full fixed-kernel
extension estimate. -/
theorem gWith_semidirect_extension_le_of_odd_action_cover
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H]
    [Group T] [Finite T] [Finite I] (φ : T →* MulAut H) (hT : IsPGroup 2 T)
    (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤) {n B k : ℕ}
    (hN : Nat.card N = 2 ^ n) (hk : k = 9 ∨ k = 15) (hH : Nat.card H = k)
    (A : (H →* MulAut N) → Prop) (hA : Nat.card {f // A f} ≤ B)
    (hstable : ∀ (f f' : H →* MulAut N), f.range = f'.range → A f → A f')
    (hcover : ∀ f : H →* MulAut N, ∃ e : MulAut N, A ((MulAut.conj e).toMonoidHom.comp f)) :
    gWith (fun E => Nonempty (GroupExtension N E (H ⋊[φ] T)))
      (Nat.card N * Nat.card (H ⋊[φ] T)) ≤
        B * 2 ^ (Nat.card I * (n ^ 2 / 2) + n * (Nat.card T * Nat.card I)) := by
  apply gWith_semidirect_extension_le_of_action_cover N H T I φ z hz hN A
    (fun f => normalizerSylowTwo f.range) (fun f => isPGroup_normalizerSylowTwo f.range) hA
  intro E S
  obtain ⟨D, K, hK, hLift⟩ :=
    S.exists_semidirectSection_with_complementLift_in_two_subgroup_of_nine_or_fifteen hk hN hH hT
  let α := D.normalLift
  let l (i : I) := D.complementLift (z i)
  let L := K ⊓ Subgroup.normalizer (α.range : Set E)
  have hL : IsPGroup 2 L := hK.to_le inf_le_left
  have hl (i : I) : l i ∈ L := ⟨hLift (z i), complementLift_mem_normalizer D (z i)⟩
  obtain ⟨e, he⟩ := hcover (S.conjAct.comp α)
  let S₁ := changeKernel e⁻¹ S
  have hAct : S₁.conjAct.comp α = (MulAut.conj e).toMonoidHom.comp (S.conjAct.comp α) := by
    apply MonoidHom.ext
    intro h
    change (changeKernel e⁻¹ S).conjAct (α h) = _
    rw [conjAct_changeKernel_eq, inv_inv]
    rfl
  obtain ⟨f, hImage, hActions⟩ := exists_changeKernel_normalizerSylowTwo S₁ α L l hL inf_le_right hl
  refine ⟨changeKernel f S₁, α, l, D.normalLift_rightHom, fun i => D.complementLift_rightHom (z i),
    fun i => D.commute (z i), hstable _ _ hImage.symm (hAct.symm ▸ he), ?_⟩
  rw [hImage]
  exact hActions

end Erdos1160

/-- info: 'Erdos1160.gWith_semidirect_extension_le_of_odd_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_semidirect_extension_le_of_odd_action_cover
