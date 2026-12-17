module

public import Erdos1160.HigmanSimsInverseFirstDefiningLifts

/-!
# Selected third-layer generation with inverse-first second-layer marks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The next leading bracket only uses the ordinary class of the
predecessor lift. -/
theorem simsSuccessorPairMark_eq_of_leftProject_eq {n : ℕ}
    (u v : simsOrdinaryCentralTerm G n)
    (h : simsOrdinaryLayerProject G n u = simsOrdinaryLayerProject G n v) (x : G) :
    simsSuccessorPairMark u x = simsSuccessorPairMark v x := by
  let a := (u : G) / (v : G)
  let q := QuotientGroup.mk' (simsOrdinaryCentralTerm G (n + 2))
  have ha' : u / v ∈ (simsOrdinaryCentralTerm G (n + 1)).subgroupOf (simsOrdinaryCentralTerm G n) :=
    QuotientGroup.eq_iff_div_mem.mp h
  have ha : a ∈ simsOrdinaryCentralTerm G (n + 1) := ha'
  have hu : (u : G) = a * (v : G) := (div_mul_cancel _ _).symm
  have hkill (z : G) : q ⁅a, z⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator ha (mem_top z))
  have hcentral (z : G) : Commute (q a) (q z) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact hkill z
  have hbracket : q ⁅(u : G), x⁆ = q ⁅(v : G), x⁆ := by
    rw [hu, map_commutatorElement, map_mul, commutatorElement_mul_left_eq_conj_mul]
    have hx : ⁅q a, q x⁆ = 1 := (hcentral x).commutator_eq
    have hvx : Commute (q a) ⁅q (v : G), q x⁆ := by
      rw [← map_commutatorElement]
      exact hcentral ⁅(v : G), x⁆
    rw [hx, mul_one, hvx.eq, mul_inv_cancel_right, ← map_commutatorElement]
  apply QuotientGroup.eq_iff_div_mem.mpr
  change ⁅(u : G), x⁆ / ⁅(v : G), x⁆ ∈ simsOrdinaryCentralTerm G (n + 2)
  exact QuotientGroup.eq_iff_div_mem.mp hbracket

/-- Selecting the third layer requires the ordinary second-layer classes
of the defining brackets. The predecessor representatives may be the
exact inverse-first words chosen for the global stored chart. -/
theorem simsSelectedThirdLayerMarks_generate_of_projected_defining [Finite G]
    (hG : IsPGroup 2 G) {s : ℕ} (L : SimsMarkedOrdinaryLayer G 1) (x : Fin s → G)
    (a b : Fin L.size → Fin s) (hab : ∀ j, a j < b j)
    (B : Module.Basis (Fin L.size) (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (x (a j)) (x (b j)))
    (hproj : ∀ j, simsOrdinaryLayerProject G 1 (L.mark j) = ordinarySecondCommutator (x (a j)) (x (b j)))
    (hfull : closure (Set.range fun p : Fin L.size × Fin s =>
      simsSuccessorPairMark (L.mark p.1) (x p.2)) = ⊤) :
    closure (Set.range fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
      simsSuccessorPairMark (L.mark p.val.1) (x p.val.2)) = ⊤ := by
  let raw (j : Fin L.size) : simsOrdinaryCentralTerm G 1 := simsDerivedCommutator (x (a j)) (x (b j))
  have hraw (j : Fin L.size) :
      simsOrdinaryLayerProject G 1 (raw j) = simsOrdinaryLayerProject G 1 (L.mark j) := (hproj j).symm
  let L' := L.replaceRepresentatives raw hraw
  have he (j : Fin L.size) (k : Fin s) :
      simsSuccessorPairMark (L'.mark j) (x k) = simsSuccessorPairMark (L.mark j) (x k) :=
    simsSuccessorPairMark_eq_of_leftProject_eq _ _ (hraw j) (x k)
  have hfull' : closure (Set.range fun p : Fin L.size × Fin s =>
      simsSuccessorPairMark (L'.mark p.1) (x p.2)) = ⊤ := by
    simpa only [he] using hfull
  have h := simsSelectedThirdLayerMarks_generate hG L' x a b hab B hB (fun _ => rfl) hfull'
  have hmarks :
      (fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
        simsSuccessorPairMark (L'.mark p.val.1) (x p.val.2)) =
      (fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
        simsSuccessorPairMark (L.mark p.val.1) (x p.val.2)) :=
    funext fun p => he p.val.1 p.val.2
  exact (congrArg (fun f => closure (Set.range f)) hmarks).symm.trans h

/-- The leading-class hypothesis holds for exact inverse-first second-layer
defining marks, even when the two raw commutators differ at higher weight. -/
theorem simsSelectedThirdLayerMarks_generate_of_inverseFirst_second [Finite G]
    (hG : IsPGroup 2 G) {s : ℕ} (L : SimsMarkedOrdinaryLayer G 1) (x : Fin s → G)
    (a b : Fin L.size → Fin s) (hab : ∀ j, a j < b j)
    (B : Module.Basis (Fin L.size) (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (x (a j)) (x (b j)))
    (hmark : ∀ j, (L.mark j : G) = ⁅(x (a j))⁻¹, (x (b j))⁻¹⁆)
    (hfull : closure (Set.range fun p : Fin L.size × Fin s =>
      simsSuccessorPairMark (L.mark p.1) (x p.2)) = ⊤) :
    closure (Set.range fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
      simsSuccessorPairMark (L.mark p.val.1) (x p.val.2)) = ⊤ := by
  apply simsSelectedThirdLayerMarks_generate_of_projected_defining hG L x a b hab B hB _ hfull
  intro j
  have he : L.mark j = simsDerivedCommutator (x (a j))⁻¹ (x (b j))⁻¹ := Subtype.ext (hmark j)
  rw [he]
  exact ordinarySecondCommutator_inv_inv (x (a j)) (x (b j))

end Erdos1160.Higman
