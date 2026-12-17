module

public import Erdos1160.HigmanSimsMatchedSameCut
public import Erdos1160.HigmanSimsCyclicMixedSlices

/-!
# Cyclic equation in the actual matched strips
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]

/-- Restrict the actual strong second strip to the weight-one matched
group. Its kernel at the ordinary second quotient lies in the matched
third group. The cyclic slices therefore read its actual mixed words. -/
theorem exists_simsMatchedCyclicMixedSlices {ξ s : ℕ}
    (e₁ : simsWeightStrip G 1 (1 + ξ) ≃* simsWeightStrip H 1 (1 + ξ))
    (e₂ : simsWeightStrip G 2 (3 + ξ) ≃* simsWeightStrip H 2 (3 + ξ))
    (e₃ : simsWeightStrip G 3 (3 + ξ) ≃* simsWeightStrip H 3 (3 + ξ))
    (e₄ : simsWeightStrip G 4 (4 + ξ) ≃* simsWeightStrip H 4 (4 + ξ))
    (hR : simsWeightMatchedAtCut e₂ ≤ simsWeightMatchedPairs e₁)
    (hS : simsWeightMatchedPairs e₃ ≤ simsWeightMatchedPairs e₁)
    (hN : simsWeightMatchedPairs e₄ ≤ simsWeightMatchedPairs e₃)
    (hRS : ⁅simsWeightMatchedAtCut e₂, simsWeightMatchedPairs e₁⁆ ≤ simsWeightMatchedPairs e₃)
    (hSN : ⁅simsWeightMatchedPairs e₃, simsWeightMatchedPairs e₁⁆ ≤ simsWeightMatchedPairs e₄)
    (h23 : e₂.toMonoidHom.comp
        (simsWeightStripTruncate G (show 2 ≤ 3 from by decide) (le_rfl : 3 + ξ ≤ 3 + ξ)) =
      (simsWeightStripTruncate H (show 2 ≤ 3 from by decide) (le_rfl : 3 + ξ ≤ 3 + ξ)).comp
        e₃.toMonoidHom)
    (x : Fin s → simsWeightMatchedPairs e₁)
    (hcore : ∀ a b, ⁅(x a : G × H), (x b : G × H)⁆ ∈ simsWeightMatchedAtCut e₂)
    (χ : simsWeightMatchedPairs e₃ →* A)
    (hχ : ∀ v : simsWeightMatchedPairs e₃, (v : G × H) ∈ simsWeightMatchedPairs e₄ → χ v = 1) :
    let u (a b : Fin s) : simsWeightMatchedAtCut e₂ := ⟨⁅(x a : G × H), (x b : G × H)⁆, hcore a b⟩
    let B (a b : Fin s) : simsWeightStrip G 2 3 :=
      simsWeightStripMap G 2 3 (simsWeightMatchedAtCut_first e₂ (u a b))
    let v (a b k : Fin s) : simsWeightMatchedPairs e₃ :=
      ⟨⁅(u a b : G × H)⁻¹, (x k : G × H)⁻¹⁆,
        hRS (commutator_mem_commutator ((simsWeightMatchedAtCut e₂).inv_mem (hcore a b))
          ((simsWeightMatchedPairs e₁).inv_mem (x k).property))⟩
    ∃ δ : Fin s → simsWeightStrip G 2 3 →* A,
      (∀ a b k, δ k (B a b) = χ (v a b k)) ∧
      ∀ a b k, δ k (B a b) * δ a (B b k) * δ b (B k a) = 1 := by
  let P := simsWeightMatchedPairs e₁
  let R := (simsWeightMatchedAtCut e₂).subgroupOf P
  let S := (simsWeightMatchedPairs e₃).subgroupOf P
  let N := (simsWeightMatchedPairs e₄).subgroupOf P
  let f := Subgroup.subgroupOfEquivOfLe hR
  let g := Subgroup.subgroupOfEquivOfLe hS
  let π' := (simsWeightStripMap G 2 3).comp (simsWeightMatchedAtCut_first e₂)
  let π : R →* simsWeightStrip G 2 3 := π'.comp f.toMonoidHom
  have hπ : Function.Surjective π := (simsWeightStripMap_surjective G 2 3).comp
    ((simsWeightMatchedAtCut_first_surjective e₂).comp f.surjective)
  have hker : π.ker.map R.subtype ≤ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : f z ∈ π'.ker := hz
    exact simsWeightMatchedAtCut_secondKer_le_third (Nat.le_add_right 3 ξ) e₂ e₃ h23
      (mem_map_of_mem (simsWeightMatchedAtCut e₂).subtype hz')
  have hRS' : ⁅R, ⊤⁆ ≤ S := by
    apply commutator_le.mpr
    intro u hu w _
    exact hRS (commutator_mem_commutator hu w.property)
  have hSN' : ⁅S, ⊤⁆ ≤ N := by
    apply commutator_le.mpr
    intro u hu w _
    exact hSN (commutator_mem_commutator hu w.property)
  have hNS' : N ≤ S := fun _ hw => hN hw
  have hx (a b : Fin s) : ⁅x a, x b⁆ ∈ R := hcore a b
  obtain ⟨δ, hδ, hcyc⟩ := exists_simsCyclicMixedSlices hRS' hSN' hNS'
    (χ.comp g.toMonoidHom) (fun v hv => hχ (g v) hv) π hπ hker x hx
  exact ⟨δ, fun a b k => hδ k (⟨⁅x a, x b⁆, hx a b⟩ : R), hcyc⟩

end Erdos1160.Higman
