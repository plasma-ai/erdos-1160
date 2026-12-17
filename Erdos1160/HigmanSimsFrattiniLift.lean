module

public import Erdos1160.HigmanOrdinarySimsFlag

import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group

/-!
# Frattini lifts of Sims defining commutators
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

local notation "𝔽₂" => ZMod 2

/-- The second quotient of the ordinary lower central series. -/
abbrev OrdinarySecondQuotient (G : Type*) [Group G] :=
  (commutator G) ⧸ ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G)

/-- The image of the raw commutator in the ordinary second quotient. -/
def ordinarySecondCommutator {G : Type*} [Group G] (x y : G) : OrdinarySecondQuotient G :=
  QuotientGroup.mk' (((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G))
    ⟨⁅x, y⁆, commutator_mem_commutator (mem_top x) (mem_top y)⟩

/-- The commutator convention with both inverses first has the same image
in the ordinary second quotient. This calculation keeps the raw lifts explicit. -/
theorem ordinarySecondCommutator_inv_inv {G : Type*} [Group G] (x y : G) :
    ordinarySecondCommutator x⁻¹ y⁻¹ = ordinarySecondCommutator x y := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  change ⁅x⁻¹, y⁻¹⁆ / ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
  have he : ⁅x⁻¹, y⁻¹⁆ / ⁅x, y⁆ = ⁅(x * y)⁻¹, ⁅x, y⁆⁆ := by
    simp only [div_eq_mul_inv, commutatorElement_def]
    group
  rw [he, show (2 : ℕ) = 1 + 1 by rfl, lowerCentralSeries_succ, top_lowerCentralSeries_one,
    commutator_comm]
  exact commutator_mem_commutator (mem_top _) (commutator_mem_commutator (mem_top x) (mem_top y))

/-- Spanning the binary leading space suffices to generate the ordinary second
quotient of a finite 2-group. -/
theorem ordinarySecondQuotient_closure_eq_top {G I : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (a : I → commutator G)
    (hspan : Submodule.span 𝔽₂ (Set.range fun i => Additive.ofMul
      (QuotientGroup.mk' ((exponentTwoLayer (commutator G)).subgroupOf (commutator G)) (a i))) = ⊤) :
    closure (Set.range fun i =>
      QuotientGroup.mk' (((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G))
        (a i)) = ⊤ := by
  let D := commutator G
  let R := (⊤ : Subgroup G).lowerCentralSeries 2
  let T := R.subgroupOf D
  let N := (exponentTwoLayer D).subgroupOf D
  let q := QuotientGroup.mk' N
  let C := closure (Set.range a)
  have hR : R ≤ D := by
    change R ≤ commutator G
    rw [← top_lowerCentralSeries_one]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by decide)
  have hN : N = T ⊔ frattini D := by
    change (exponentTwoLayer D).subgroupOf D = _
    rw [ordinaryLeadingDenominator_eq hG, subgroupOf_sup hR (map_subtype_le _)]
    change T ⊔ ((frattini D).map D.subtype).comap D.subtype = T ⊔ frattini D
    rw [comap_map_eq_self_of_injective D.subtype_injective]
  have hq : C.map q = ⊤ := by
    let W : Submodule 𝔽₂ (OrdinaryLeadingSpace G) :=
      AddSubgroup.toZModSubmodule 2 (C.map q).toAddSubgroup
    have hle : Submodule.span 𝔽₂ (Set.range fun i => Additive.ofMul (q (a i))) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change q (a i) ∈ C.map q
      exact mem_map_of_mem _ (subset_closure ⟨i, rfl⟩)
    change Submodule.span 𝔽₂ (Set.range fun i => Additive.ofMul (q (a i))) = ⊤ at hspan
    rw [hspan] at hle
    exact top_unique fun z _ => hle (show Additive.ofMul z ∈
      (⊤ : Submodule 𝔽₂ (OrdinaryLeadingSpace G)) from Submodule.mem_top)
  have hNC : N ⊔ C = ⊤ := by
    rw [← QuotientGroup.comap_map_mk' N, hq, comap_top]
  have hC : C ⊔ T = ⊤ := by
    apply frattini_nongenerating
    rw [sup_assoc, ← hN, sup_comm C N]
    exact hNC
  let π := QuotientGroup.mk' T
  have hgen := congrArg (Subgroup.map π) hC
  rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq, MonoidHom.map_closure,
    ← Set.range_comp, Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective T)]
    at hgen
  exact hgen

/-- Actual defining commutators whose binary classes are a basis generate the
ordinary second quotient. The raw lifts keep the same commutator convention. -/
theorem ordinarySimsDefiningBasis_generates {G I : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (u v : I → G) (B : Module.Basis I 𝔽₂ (OrdinaryLeadingSpace G))
    (hB : ∀ i, B i = ordinaryCommutatorClass (u i) (v i)) :
    closure (Set.range fun i => ordinarySecondCommutator (u i) (v i)) = ⊤ := by
  let a (i : I) : commutator G :=
    ⟨⁅u i, v i⁆, commutator_mem_commutator (mem_top (u i)) (mem_top (v i))⟩
  apply ordinarySecondQuotient_closure_eq_top hG a
  change Submodule.span 𝔽₂ (Set.range (fun i => ordinaryCommutatorClass (u i) (v i))) = ⊤
  rw [← funext hB, B.span_eq]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.ordinarySecondCommutator_inv_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.ordinarySecondCommutator_inv_inv

/-- info: 'Erdos1160.Higman.ordinarySecondQuotient_closure_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.ordinarySecondQuotient_closure_eq_top

/-- info: 'Erdos1160.Higman.ordinarySimsDefiningBasis_generates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.ordinarySimsDefiningBasis_generates
