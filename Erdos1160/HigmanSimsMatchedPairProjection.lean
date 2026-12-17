module

public import Erdos1160.HigmanSimsMatchedPairCommutator

/-!
# Projection compatibility of matched lower central strips
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- Project a later cut of the ordinary lower central series to an earlier cut. -/
def simsWeightCutMap (G : Type*) [Group G] {c d : ℕ} (hcd : c ≤ d) :
    (G ⧸ simsWeightSubgroup G d) →* (G ⧸ simsWeightSubgroup G c) :=
  QuotientGroup.lift _ (simsWeightProjection G c) fun g hg =>
    (QuotientGroup.eq_one_iff g).mpr (simsWeightSubgroup_antitone hcd hg)

@[simp]
theorem simsWeightCutMap_projection (G : Type*) [Group G] {c d : ℕ} (hcd : c ≤ d) (g : G) :
    simsWeightCutMap G hcd (simsWeightProjection G d g) = simsWeightProjection G c g := rfl

/-- Restrict the projection between cuts to two nested lower central terms. -/
def simsWeightStripTruncate (G : Type*) [Group G] {i j c d : ℕ}
    (hij : i ≤ j) (hcd : c ≤ d) : simsWeightStrip G j d →* simsWeightStrip G i c :=
  ((simsWeightCutMap G hcd).comp (simsWeightStrip G j d).subtype).codRestrict _ fun a => by
    obtain ⟨g, hg, he⟩ := mem_map.mp a.property
    change simsWeightCutMap G hcd (a : G ⧸ simsWeightSubgroup G d) ∈ _
    rw [← he, simsWeightCutMap_projection]
    exact mem_map_of_mem (simsWeightProjection G c) (simsWeightSubgroup_antitone hij hg)

/-- Match of the projected generating marks gives the subgroup inclusion
between degrees. The diagram on general elements follows from generation. -/
theorem simsWeightMatchedPairs_le_of_projected_marks {i j ξ : ℕ} (hij : i ≤ j)
    (eᵢ : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (eⱼ : simsWeightStrip G j (j + ξ) ≃* simsWeightStrip H j (j + ξ))
    {I : Type*} (x : I → simsWeightStrip G j (j + ξ)) (hx : closure (Set.range x) = ⊤)
    (hmark : ∀ a, eᵢ (simsWeightStripTruncate G hij (Nat.add_le_add_right hij ξ) (x a)) =
      simsWeightStripTruncate H hij (Nat.add_le_add_right hij ξ) (eⱼ (x a))) :
    simsWeightMatchedPairs eⱼ ≤ simsWeightMatchedPairs eᵢ := by
  let hcd : i + ξ ≤ j + ξ := Nat.add_le_add_right hij ξ
  let f := simsWeightStripTruncate G hij hcd
  let g := simsWeightStripTruncate H hij hcd
  have he : eᵢ.toMonoidHom.comp f = g.comp eⱼ.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense hx
    rintro _ ⟨a, rfl⟩
    exact hmark a
  intro z hz
  obtain ⟨⟨hz₀, hz₁⟩, a, ha₀, ha₁⟩ := mem_simsMatchedPairs.mp hz
  refine mem_simsMatchedPairs.mpr
    ⟨⟨simsWeightSubgroup_antitone hij hz₀, simsWeightSubgroup_antitone hij hz₁⟩, f a, ?_, ?_⟩
  · change simsWeightCutMap G hcd (a : G ⧸ simsWeightSubgroup G (j + ξ)) = _
    rw [ha₀, simsWeightCutMap_projection]
  · change (eᵢ (f a) : H ⧸ simsWeightSubgroup H (i + ξ)) = _
    have hh : eᵢ (f a) = g (eⱼ a) := DFunLike.congr_fun he a
    rw [hh]
    change simsWeightCutMap H hcd (eⱼ a : H ⧸ simsWeightSubgroup H (j + ξ)) = _
    rw [ha₁, simsWeightCutMap_projection]

end Erdos1160.Higman
