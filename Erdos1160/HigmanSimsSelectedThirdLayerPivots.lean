module

public import Erdos1160.HigmanSimsSelectedThirdLayerGeneration

/-!
# Actual defining third-layer lifts selected from the paid mixed positions
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G] [Finite G]

/-- The retained mixed positions in the original predecessor/core order. -/
def simsSelectedThirdPositions {r s : ℕ} (b : Fin r → Fin s) : Finset (Fin (r * s)) :=
  Finset.univ.filter fun i =>
    let p := finProdFinEquiv.symm i
    p.2 ≤ b p.1

/-- Decode a retained position in the original order. -/
def simsSelectedThirdLabel {r s : ℕ} (b : Fin r → Fin s)
    (i : Fin (simsSelectedThirdPositions b).card) : Fin r × Fin s :=
  finProdFinEquiv.symm ((simsSelectedThirdPositions b).orderEmbOfFin rfl i)

theorem simsSelectedThirdLabel_selected {r s : ℕ} (b : Fin r → Fin s)
    (i : Fin (simsSelectedThirdPositions b).card) :
    (simsSelectedThirdLabel b i).2 ≤ b (simsSelectedThirdLabel b i).1 :=
  (Finset.mem_filter.mp ((simsSelectedThirdPositions b).orderEmbOfFin_mem rfl i)).2

/-- The increasing selected list reaches each retained pair position. -/
theorem simsSelectedThirdLabel_exists {r s : ℕ} (b : Fin r → Fin s)
    (p : Fin r × Fin s) (hp : p.2 ≤ b p.1) :
    ∃ i, simsSelectedThirdLabel b i = p := by
  have hmem : finProdFinEquiv p ∈ simsSelectedThirdPositions b := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa only [Equiv.symm_apply_apply] using hp⟩
  have he : finProdFinEquiv p ∈ Set.range ((simsSelectedThirdPositions b).orderEmbOfFin rfl) := by
    rwa [Finset.range_orderEmbOfFin]
  obtain ⟨i, hi⟩ := he
  exact ⟨i, (congrArg finProdFinEquiv.symm hi).trans (Equiv.symm_apply_apply _ _)⟩

/-- A retained position has the same count as the corresponding row of the
zero-based defining threshold. -/
theorem card_simsSelectedThirdPositions {r s : ℕ} (b : Fin r → Fin s)
    (d : Fin s → ℕ) (hd : ∀ k, d k ≤ r) (horder : ∀ k j, k ≤ b j ↔ d k ≤ j.val) :
    (simsSelectedThirdPositions b).card = ∑ k : Fin s, (r - d k) := by
  let e : Fin (r * s) ≃ Fin s × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  have he (i : Fin (r * s)) :
      i ∈ simsSelectedThirdPositions b ↔ d (e i).1 ≤ (e i).2.val := by
    change i ∈ simsSelectedThirdPositions b ↔ d (finProdFinEquiv.symm i).2 ≤
      (finProdFinEquiv.symm i).1.val
    rw [simsSelectedThirdPositions, Finset.mem_filter]
    exact ⟨fun h => (horder _ _).mp h.2, fun h => ⟨Finset.mem_univ _, (horder _ _).mpr h⟩⟩
  calc
    _ = Nat.card ↥(simsSelectedThirdPositions b) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card {p : Fin s × Fin r // d p.1 ≤ p.2.val} := Nat.card_congr (e.subtypeEquiv he)
    _ = _ := card_simsSelectedRelations d hd

/-- A minimal ordered third-layer marking can be chosen from the retained
positions. Each chosen raw bracket is exactly the corresponding lift. -/
theorem exists_simsSelectedThirdLayerPivots (hG : IsPGroup 2 G) {s : ℕ}
    (L : SimsMarkedOrdinaryLayer G 1) (x : Fin s → G) (b : Fin L.size → Fin s)
    (hgen : closure (Set.range fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
      simsSuccessorPairMark (L.mark p.val.1) (x p.val.2)) = ⊤) :
    ∃ (M : SimsMarkedOrdinaryLayer G 2)
      (sel : SimsOrderedSelection (simsSelectedThirdPositions b).card M.size),
      M.size = Group.rank (SimsOrdinaryLayer G 2) ∧
      ∀ j,
        let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
        M.mark j = simsSuccessorPairLift (L.mark p.1) (x p.2) := by
  let T := SimsOrdinaryLayer G 2
  let : CommGroup T := { (inferInstance : Group T) with
    mul_comm := (simsOrdinaryLayer_isMulCommutative G 2).is_comm.comm }
  let S := simsOrdinaryCentralTerm G 2
  let N := (simsOrdinaryCentralTerm G 3).subgroupOf S
  have hT : IsPGroup 2 T := (hG.to_subgroup S).to_quotient N
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := hT.exists_card_eq
  let mark (i : Fin (simsSelectedThirdPositions b).card) : T :=
    let p := simsSelectedThirdLabel b i
    simsSuccessorPairMark (L.mark p.1) (x p.2)
  have hmgen : closure (Set.range mark) = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply closure_mono
    rintro _ ⟨p, rfl⟩
    obtain ⟨i, hi⟩ := simsSelectedThirdLabel_exists b p.val p.property
    exact ⟨i, by simp only [mark, hi]⟩
  obtain ⟨sel, _, ρ, _, hpos, hgenerates, _, hradix, _⟩ :=
    exists_simsSortedLayerRadices_of_generating_tuple mark hmgen hm
  let lift (j : Fin (Group.rank T)) : S :=
    let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
    simsSuccessorPairLift (L.mark p.1) (x p.2)
  let M : SimsMarkedOrdinaryLayer G 2 := ⟨Group.rank T, lift, ρ, hpos, hgenerates, hradix⟩
  exact ⟨M, sel, rfl, fun _ => rfl⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.exists_simsSelectedThirdLayerPivots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsSelectedThirdLayerPivots
