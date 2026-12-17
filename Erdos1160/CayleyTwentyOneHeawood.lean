module

public import Erdos1160.CayleyTwentyOneGraph
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# The rooted stabilizer of the nonabelian exceptional graph
-/

@[expose] public section

namespace Erdos1160

open Equiv

private def heawoodAdj := cayley21Adj 2 [7, 12, 14, 15]

private def heawoodWalkTwo (v w : Fin 21) : ℕ :=
  (List.finRange 21).countP fun x => heawoodAdj v x && heawoodAdj x w

private theorem heawoodWalkTwo_invariant (p : Perm (Fin 21))
    (hAdj : ∀ v w, heawoodAdj (p v) (p w) = heawoodAdj v w) (v w : Fin 21) :
    heawoodWalkTwo (p v) (p w) = heawoodWalkTwo v w := calc
  _ = ((List.finRange 21).map p).countP (fun x => heawoodAdj (p v) x && heawoodAdj x (p w)) :=
    (p.map_finRange_perm.countP_eq _).symm
  _ = _ := by
    rw [List.countP_map]
    exact (List.Perm.refl _).countP_congr fun x _ => by
      simp only [Function.comp_apply, hAdj]

private def heawoodVertexEntry (v w : Fin 21) : ℕ :=
  (if v = w then 1 else 0) + (if heawoodAdj v w then 2 else 0) + 4 * heawoodWalkTwo v w

private def heawoodVertexCode (v : Fin 21) : ℕ :=
  ((heawoodVertexEntry v 0 * 32 + heawoodVertexEntry v 7) * 32 +
    heawoodVertexEntry v 12) * 32 + heawoodVertexEntry v 2

private def heawoodCodeTable (v : Fin 21) : ℕ :=
  let codes : Array ℕ := #[563396, 131204, 137233, 4100, 132, 131264, 135168,
    214150, 131200, 4230, 4228, 135168, 201248, 4, 202884, 200896, 4102, 137222, 0, 131268, 128]
  (codes[v.val]?).getD 0

private theorem heawoodVertexCode_eq_table : ∀ v, heawoodVertexCode v = heawoodCodeTable v := by
  decide +kernel

private theorem heawoodCodeTable_fixed_four : ∀ v, heawoodCodeTable v = heawoodCodeTable 4 → v = 4 := by
  decide +kernel

private theorem heawoodCodeTable_injective_with_four :
    Function.Injective (fun v => (heawoodCodeTable v, heawoodAdj v 4)) := by
  change ∀ v w : Fin 21, (heawoodCodeTable v, heawoodAdj v 4) =
    (heawoodCodeTable w, heawoodAdj w 4) → v = w
  decide +kernel

private theorem heawood_eq_id_of_fix_base (p : Perm (Fin 21))
    (hAdj : ∀ v w, heawoodAdj (p v) (p w) = heawoodAdj v w)
    (h0 : p 0 = 0) (h7 : p 7 = 7) (h12 : p 12 = 12) (h2 : p 2 = 2) : p = 1 := by
  have hentry (v w : Fin 21) (hw : p w = w) :
      heawoodVertexEntry (p v) w = heawoodVertexEntry v w := by
    have heq : p v = w ↔ v = w :=
      ⟨fun h => p.injective (h.trans hw.symm), by rintro rfl; exact hw⟩
    have ha : heawoodAdj (p v) w = heawoodAdj v w := by
      simpa only [hw] using hAdj v w
    have hwalk : heawoodWalkTwo (p v) w = heawoodWalkTwo v w := by
      simpa only [hw] using heawoodWalkTwo_invariant p hAdj v w
    simp only [heawoodVertexEntry, heq, ha, hwalk]
  have hcode (v : Fin 21) : heawoodCodeTable (p v) = heawoodCodeTable v := by
    rw [← heawoodVertexCode_eq_table (p v), ← heawoodVertexCode_eq_table v]
    simp only [heawoodVertexCode, hentry v 0 h0, hentry v 7 h7, hentry v 12 h12, hentry v 2 h2]
  have h4 : p 4 = 4 := heawoodCodeTable_fixed_four _ (hcode 4)
  apply Equiv.ext
  intro v
  change p v = v
  apply heawoodCodeTable_injective_with_four
  exact Prod.ext (hcode v) (by simpa only [h4] using hAdj v 4)

private def heawoodImages : List (Fin 21 × Fin 21 × Fin 21) :=
  let vertices := List.finRange 21
  let neighbors := vertices.filter (heawoodAdj 0)
  neighbors.flatMap fun i => (neighbors.filter fun j => i != j && !heawoodAdj i j).flatMap fun j =>
    (vertices.filter fun k => k != 0 && heawoodAdj i k && !heawoodAdj 0 k).map fun k => (i, j, k)

private theorem heawoodImages_length : heawoodImages.length ≤ 16 := by
  decide +kernel

private theorem mem_heawoodImages (f : Cayley21RootedAut heawoodAdj) :
    (f.val 7, f.val 12, f.val 2) ∈ heawoodImages := by
  have hroot (i : Fin 21) : heawoodAdj 0 (f.val i) = heawoodAdj 0 i := by
    simpa only [f.property.1] using f.property.2 0 i
  have h07 : heawoodAdj 0 (f.val 7) = true := (hroot 7).trans (by decide)
  have h012 : heawoodAdj 0 (f.val 12) = true := (hroot 12).trans (by decide)
  have h712 : heawoodAdj (f.val 7) (f.val 12) = false := (f.property.2 7 12).trans (by decide)
  have h72 : heawoodAdj (f.val 7) (f.val 2) = true := (f.property.2 7 2).trans (by decide)
  have h02 : heawoodAdj 0 (f.val 2) = false := (hroot 2).trans (by decide)
  have hne : f.val 7 ≠ f.val 12 := fun h => (by decide : (7 : Fin 21) ≠ 12) (f.val.injective h)
  have h2ne : f.val 2 ≠ 0 := fun h =>
    (by decide : (2 : Fin 21) ≠ 0) (f.val.injective (h.trans f.property.1.symm))
  unfold heawoodImages
  refine List.mem_flatMap.mpr ⟨f.val 7, List.mem_filter.mpr ⟨List.mem_finRange _, h07⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨f.val 12, ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _, h012⟩, by simp [hne, h712]⟩
  · exact List.mem_map.mpr ⟨f.val 2,
      List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h2ne, h72, h02]⟩, rfl⟩

/-- The images of vertices 7, 12, and 2 determine a rooted automorphism.
The adjacency conditions allow at most sixteen image triples. -/
theorem card_cayley21Heawood_rootedAut_le :
    Nat.card (Cayley21RootedAut (cayley21Adj 2 [7, 12, 14, 15])) ≤ 16 := by
  classical
  let X := Cayley21RootedAut heawoodAdj
  let T := heawoodImages.toFinset
  let code (f : X) : T := ⟨(f.val 7, f.val 12, f.val 2),
    List.mem_toFinset.mpr (mem_heawoodImages f)⟩
  have hcode : Function.Injective code := by
    intro f g hfg
    have heq : (f.val 7, f.val 12, f.val 2) = (g.val 7, g.val 12, g.val 2) :=
      congrArg Subtype.val hfg
    let p := f.val.trans g.val.symm
    have hfix (v : Fin 21) (h : f.val v = g.val v) : p v = v := by
      change g.val.symm (f.val v) = v
      rw [h, Equiv.symm_apply_apply]
    have hAdj (v w : Fin 21) : heawoodAdj (p v) (p w) = heawoodAdj v w := calc
      _ = heawoodAdj (g.val (p v)) (g.val (p w)) := (g.property.2 _ _).symm
      _ = heawoodAdj (f.val v) (f.val w) := by simp [p]
      _ = _ := f.property.2 _ _
    have hp := heawood_eq_id_of_fix_base p hAdj (hfix 0 (f.property.1.trans g.property.1.symm))
      (hfix 7 (congrArg Prod.fst heq)) (hfix 12 (congrArg (fun t => t.2.1) heq))
      (hfix 2 (congrArg (fun t => t.2.2) heq))
    apply Subtype.ext
    apply Equiv.ext
    intro v
    apply g.val.symm.injective
    simpa only [p, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply]
      using congrArg (fun q : Perm (Fin 21) => q v) hp
  calc
    Nat.card X ≤ Nat.card T := Nat.card_le_card_of_injective code hcode
    _ = T.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ heawoodImages.length := List.toFinset_card_le heawoodImages
    _ ≤ 16 := heawoodImages_length

end Erdos1160

/-- info: 'Erdos1160.card_cayley21Heawood_rootedAut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_cayley21Heawood_rootedAut_le
