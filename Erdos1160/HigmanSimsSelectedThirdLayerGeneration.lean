module

public import Erdos1160.HigmanSimsCoreLayerRecursion
public import Erdos1160.HigmanSimsSelectedActualRecovery

/-!
# The selected leading mixed brackets generate the ordinary third layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G]

/-- The core brackets retained by the Sims order already generate the
ordinary third layer. The omission rule is justified in the quotient by
the retained brackets using the homogeneous cyclic equation. -/
theorem simsSelectedThirdLayerMarks_generate (hG : IsPGroup 2 G) {s : ℕ}
    (L : SimsMarkedOrdinaryLayer G 1) (x : Fin s → G) (a b : Fin L.size → Fin s)
    (hab : ∀ j, a j < b j)
    (B : Module.Basis (Fin L.size) (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (x (a j)) (x (b j)))
    (hmark : ∀ j, (L.mark j : G) = ⁅x (a j), x (b j)⁆)
    (hfull : closure (Set.range fun p : Fin L.size × Fin s =>
      simsSuccessorPairMark (L.mark p.1) (x p.2)) = ⊤) :
    closure (Set.range fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
      simsSuccessorPairMark (L.mark p.val.1) (x p.val.2)) = ⊤ := by
  let S := simsOrdinaryCentralTerm G 2
  let T := SimsOrdinaryLayer G 2
  let pairs (p : Fin L.size × Fin s) := simsSuccessorPairMark (L.mark p.1) (x p.2)
  let D : Subgroup T := closure (Set.range fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} => pairs p.val)
  let : CommGroup T := { (inferInstance : Group T) with
    mul_comm := (simsOrdinaryLayer_isMulCommutative G 2).is_comm.comm }
  let q := QuotientGroup.mk' D
  let χ : S →* T ⧸ D := q.comp (simsOrdinaryLayerProject G 2)
  have hχ (z : G) (v : S) : χ (MulAut.conjNormal z v) = χ v := by
    change q (simsOrdinaryLayerProject G 2 (MulAut.conjNormal z v)) = q (simsOrdinaryLayerProject G 2 v)
    apply congrArg q
    apply QuotientGroup.eq_iff_div_mem.mpr
    change (z * (v : G) * z⁻¹) / (v : G) ∈ simsOrdinaryCentralTerm G 3
    rw [div_eq_mul_inv, ← commutatorElement_def]
    change ⁅z, (v : G)⁆ ∈ ⁅S, (⊤ : Subgroup G)⁆
    rw [commutator_comm]
    exact commutator_mem_commutator (mem_top z) v.property
  let p := MonoidHom.id G
  have hp : Function.Surjective p := Function.surjective_id
  let π := simsOrdinarySecondProjection p hp
  let hRS := simsComparisonDerived_brackets p hp
  obtain ⟨δ, hδ, hcyc⟩ := exists_simsComparisonSlices
    (R := commutator G) (S := S) le_rfl hRS χ hχ π
    (simsOrdinarySecondProjection_surjective p hp) (simsOrdinarySecondProjection_ker_le p hp) x
  have hproj (u v : Fin s) :
      π (simsDerivedCommutator (x u) (x v)) = ordinarySecondCommutator (x u) (x v) :=
    simsOrdinarySecondProjection_commutator p hp _ _
  have hread (k : Fin s) (j : Fin L.size) :
      δ k (ordinarySecondCommutator (x (a j)) (x (b j))) = q (pairs (j, k)) := by
    rw [← hproj, hδ]
    have he : simsDerivedCommutator (x (a j)) (x (b j)) = L.mark j :=
      Subtype.ext (hmark j).symm
    rw [he]
    rfl
  have hsel (k : Fin s) (j : Fin L.size) (hk : k ≤ b j) :
      δ k (ordinarySecondCommutator (x (a j)) (x (b j))) = 1 := by
    rw [hread]
    exact (QuotientGroup.eq_one_iff _).mpr
      (subset_closure (show pairs (j, k) ∈ Set.range (fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
        pairs p.val) from ⟨⟨(j, k), hk⟩, rfl⟩))
  have hzero := ordinarySimsMixed_eq_zero_of_selected hG x (fun k => (δ k).toAdditive) a b B hB hab
    (fun k j hk => congrArg Additive.ofMul (hsel k j hk))
    (fun k j _ => by
      have h := hcyc (a j) (b j) k
      change δ k (π (simsDerivedCommutator (x (a j)) (x (b j)))) *
        δ (a j) (π (simsDerivedCommutator (x (b j)) (x k))) *
        δ (b j) (π (simsDerivedCommutator (x k) (x (a j)))) = 1 at h
      rw [hproj, hproj, hproj] at h
      exact congrArg Additive.ofMul h)
  have hle : closure (Set.range pairs) ≤ D := by
    rw [closure_le]
    rintro _ ⟨⟨j, k⟩, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change q (pairs (j, k)) = 1
    rw [← hread]
    exact congrArg Additive.toMul
      (hzero k (Additive.ofMul (ordinarySecondCommutator (x (a j)) (x (b j)))))
  rw [show closure (Set.range pairs) = ⊤ from hfull] at hle
  exact top_unique hle

/-- The ambient third factor has the selected generating family even when
the core generates a proper subgroup of the original group. -/
theorem simsSelectedThirdLayerMarks_generate_ambient [Group.IsNilpotent G] (hG : IsPGroup 2 G) {s : ℕ}
    (C : Subgroup G) (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    (L : SimsMarkedOrdinaryLayer G 1) (x : Fin s → C) (hx : closure (Set.range x) = ⊤)
    (a b : Fin L.size → Fin s) (hab : ∀ j, a j < b j)
    (B : Module.Basis (Fin L.size) (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (x (a j) : G) (x (b j) : G))
    (hmark : ∀ j, (L.mark j : G) = ⁅(x (a j) : G), (x (b j) : G)⁆) :
    closure (Set.range fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
      simsSuccessorPairMark (L.mark p.val.1) (x p.val.2 : G)) = ⊤ := by
  let L' := L.toCore C h₂
  have hfull := simsCoreSuccessorPairMarks_generate_ambient C h₂ L'.mark x hx L'.lifts_cover
  have he (j : Fin L.size) : simsCoreTermEquiv C h₂ 0 (L'.mark j) = L.mark j :=
    (simsCoreTermEquiv C h₂ 0).apply_symm_apply (L.mark j)
  have hmarks : (fun p : Fin L.size × Fin s =>
      simsSuccessorPairMark (simsCoreTermEquiv C h₂ 0 (L'.mark p.1)) (x p.2 : G)) =
      (fun p : Fin L.size × Fin s => simsSuccessorPairMark (L.mark p.1) (x p.2 : G)) := by
    funext p
    rw [he]
  have hfull' := (congrArg (fun f => closure (Set.range f)) hmarks).symm.trans hfull
  exact simsSelectedThirdLayerMarks_generate hG L (fun k => (x k : G)) a b hab B hB hmark hfull'

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsSelectedThirdLayerMarks_generate_ambient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsSelectedThirdLayerMarks_generate_ambient
