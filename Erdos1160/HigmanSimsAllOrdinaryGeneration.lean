module

public import Erdos1160.HigmanSimsHomogeneousChartMarks

import Erdos1160.HigmanSimsCoreLayerTransfer

meta import Lean.Elab.Tactic.Omega

/-!
# Generation of all ordinary Sims layers from the actual second marks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G] [Group.IsNilpotent G]

private theorem simsHomogeneousCoreSuccessor_generate {J : Type*}
    (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    (x : J → C) (hx : closure (Set.range x) = ⊤) (i : ℕ) (hi : 2 ≤ i) :
    let core := Set.range fun k => Additive.ofMul (simsWeightStripMap G 1 2
      ⟨((x k : C) : G), mem_top _⟩)
    AddSubgroup.closure {z : SimsReadAddLayer G (i + 1) |
      ∃ (u : SimsReadAddLayer G i), ∃ v ∈ core, simsRightHomogeneousBracket G i 1 u v = z} = ⊤ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
  have he : i = d + 2 := hd.trans (Nat.add_comm 2 d)
  clear hd
  subst i
  dsimp only
  let A := simsOrdinaryCentralTerm C (d + 1)
  have hu : A ≤ closure (Set.range fun u : A => (u : C)) ⊔ simsOrdinaryCentralTerm C (d + 2) := by
    intro u hu
    have hm : u ∈ closure (Set.range fun w : A => (w : C)) := subset_closure ⟨⟨u, hu⟩, rfl⟩
    exact (le_sup_left : closure (Set.range fun w : A => (w : C)) ≤ _ ⊔ _) hm
  let mark (p : A × J) :=
    simsSuccessorPairMark (simsCoreTermEquiv C h₂ d p.1) (x p.2 : G)
  have hgen : closure (Set.range mark) = ⊤ := simsCoreSuccessorPairMarks_generate_ambient C h₂
    (fun u : A => u) x hx hu
  let E : SimsOrdinaryLayer G (d + 2) ≃* SimsReadLayer G (d + 2 + 1) :=
    simsWeightFactorEquivStrip G (d + 2 + 1)
  have hmap : closure (Set.range (E.toMonoidHom ∘ mark)) = ⊤ := by
    have h := congrArg (Subgroup.map E.toMonoidHom) hgen
    rwa [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ E.surjective] at h
  have hadd : AddSubgroup.closure (Additive.toMul ⁻¹' Set.range (E.toMonoidHom ∘ mark)) = ⊤ := by
    rw [← Subgroup.toAddSubgroup_closure, hmap]
    rfl
  apply eq_top_iff.mp at hadd
  apply eq_top_iff.mpr
  refine hadd.trans (AddSubgroup.closure_mono ?_)
  rintro z ⟨⟨u, k⟩, huz⟩
  let a : simsWeightSubgroup G (d + 2) := simsCoreTermEquiv C h₂ d u
  let b : simsWeightSubgroup G 1 := ⟨(x k : G), mem_top _⟩
  refine ⟨Additive.ofMul (simsWeightStripMap G (d + 2) (d + 2 + 1) a),
    Additive.ofMul (simsWeightStripMap G 1 2 b), Set.mem_range_self k, ?_⟩
  rw [simsRightHomogeneousBracket_actual (by omega : 0 < d + 2) Nat.zero_lt_one a b]
  exact congrArg Additive.ofMul huz

/-- Exact degree-two defining marks suffice for ordinary bracket generation
at every successor degree. -/
theorem SimsActualWeightChart.coreBracket_generates_of_secondMarks
    {n s : ℕ} {layout : SimsWeightChartLayout n 1} (Y : SimsActualWeightChart G layout)
    (core : Fin s → Fin n) (hw : ∀ k, layout.weight (core k) = 1)
    (a b : Fin (layout.layerSize 2) → Fin s)
    (hsecond : ∀ p, inverseFirstCommutator (Y.mark (core (a p)) : G) (Y.mark (core (b p)) : G) =
      (Y.mark (layout.locate 2 p) : G)) :
    let K := Set.range fun k => Y.homogeneousMark 1 (core k) (hw k).ge
    AddSubgroup.closure {z : SimsReadAddLayer G 2 |
      ∃ x ∈ K, ∃ y ∈ K, simsRightHomogeneousBracket G 1 1 x y = z} = ⊤ ∧
    ∀ i, 2 ≤ i → AddSubgroup.closure {z : SimsReadAddLayer G (i + 1) |
      ∃ (u : SimsReadAddLayer G i), ∃ v ∈ K, simsRightHomogeneousBracket G i 1 u v = z} = ⊤ := by
  intro K
  let coreLift (k : Fin s) : G := Y.mark (core k)
  let C := closure (Set.range coreLift)
  let x (k : Fin s) : C := ⟨coreLift k, subset_closure (Set.mem_range_self k)⟩
  have hx : closure (Set.range x) = ⊤ := by
    apply Subgroup.map_injective C.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    rfl
  have h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2 := by
    refine (Y.layer_cover 2 (by decide)).trans (sup_le_sup_right ?_ _)
    apply (closure_le _).mpr
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨p, rfl⟩ := layout.locate_of_weight ht
    change (Y.mark (layout.locate 2 p) : G) ∈ C.lowerCentralSeries 1
    rw [← hsecond p]
    exact commutator_mem_commutator (C.inv_mem (x (a p)).property) (C.inv_mem (x (b p)).property)
  refine ⟨?_, fun i hi => simsHomogeneousCoreSuccessor_generate C h₂ x hx i hi⟩
  apply eq_top_iff.mpr
  rw [← Y.homogeneousMarks_generate 2 (by decide)]
  apply AddSubgroup.closure_mono
  rintro _ ⟨p, rfl⟩
  refine ⟨_, Set.mem_range_self (a p), _, Set.mem_range_self (b p), ?_⟩
  let u : simsWeightSubgroup G 1 := ⟨coreLift (a p), mem_top _⟩
  let v : simsWeightSubgroup G 1 := ⟨coreLift (b p), mem_top _⟩
  change simsRightHomogeneousBracket G 1 1
    (Additive.ofMul (simsWeightStripMap G 1 2 u)) (Additive.ofMul (simsWeightStripMap G 1 2 v)) = _
  rw [simsRightHomogeneousBracket_actual_inverseFirst Nat.zero_lt_one Nat.zero_lt_one u v]
  apply congrArg Additive.ofMul
  apply congrArg (simsWeightStripMap G 2 3)
  exact Subtype.ext (hsecond p)

end Erdos1160.Higman
