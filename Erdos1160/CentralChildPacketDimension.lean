module

public import Erdos1160.CentralChildBarPacket
public import Erdos1160.CentralChildGeneratorWords
public import Erdos1160.RankFourChildKeyCount
public import Erdos1160.PackedBinaryCocycleAssignments
public import Erdos1160.MarkedIndexTwoChildCocycle

/-!
# Bounding the relation dimension of a marked child from its certified packet
-/

@[expose] public section

open Finset BigOperators Subgroup
open Erdos1160.BinaryPivot Erdos1160.RankFourChildKeys

namespace Erdos1160.CentralChild

def keyEquation (n r assignment : ℕ) (k : ZMod 2 × (Fin 4 → ZMod 2)) : ZMod 2 :=
  (∑ i, k.2 i * (if rowBit n r assignment i.val then 1 else 0)) +
    (if rowBit n r assignment 4 then 1 else 0) * k.1

private theorem splitMask_read {n : ℕ} (x : Fin n → ZMod 2) (r : ℕ) (i : Fin 5) :
    rowValue x (splitMask n r i) =
      if rowBit n r (packBinaryCoefficients x) i.val then 1 else 0 := by
  have h : rowValue x (splitMask n r i) = rowValue x (r >>> (i.val * n)) := by
    apply sum_congr rfl
    intro j _
    simp [splitMask, Nat.testBit_mod_two_pow, j.isLt, Nat.mul_comm]
  rw [h, rowValue_packBinaryCoefficients]
  rfl

private theorem key_subspace_bound (n assignment : ℕ) (rows : List ℕ) (B : ℕ)
    (hB : Nat.card {k // ∀ r ∈ rows, keyEquation n r assignment k = 0} ≤ B) :
    Nat.card {k // ∀ r ∈ rows, keyEquation n r assignment k = 0} ≤ 2 ^ B.log2 := by
  let V := ZMod 2 × (Fin 4 → ZMod 2)
  let K : Submodule (ZMod 2) V :=
    { carrier := {k | ∀ r ∈ rows, keyEquation n r assignment k = 0}
      zero_mem' := by simp [keyEquation]
      add_mem' := by
        intro x y hx hy r hr
        change (∑ i, (x.2 i + y.2 i) * _) + _ * (x.1 + y.1) = 0
        simp only [add_mul, sum_add_distrib, mul_add]
        have h₁ := hx r hr
        have h₂ := hy r hr
        unfold keyEquation at h₁ h₂
        linear_combination h₁ + h₂
      smul_mem' := by
        intro a x hx r hr
        change (∑ i, (a * x.2 i) * _) + _ * (a * x.1) = 0
        have h := hx r hr
        unfold keyEquation at h
        simp only [mul_assoc, ← mul_sum]
        linear_combination a * h }
  change Nat.card K ≤ _ at hB ⊢
  have hpow : Nat.card K = 2 ^ Module.finrank (ZMod 2) K := by rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [hpow] at hB ⊢
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_log2 (Nat.ne_zero_of_lt ((Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hB))).mpr hB

/-- The finite root table supplies the parent labels and the verified cycle equations.
The bound applies to the relation subgroup defined by the marked first extension. -/
theorem packet_relation_finrank {Q : Type} [Group Q] [Finite Q]
    (w : CentralTwoGeneratorWords Q (Fin 4)) (D : BarPacket)
    (checked : ∀ i : Fin D.cycles.size, D.Checked i.val) (e : Fin 64 → Q) (he : e 0 = 1)
    {f : Q → Q → ZMod 2} (hc : IsCentralTwoCocycle f) (hn : w.ColumnsNormalized f) (hz : f ≠ 0)
    (x : Fin D.width → ZMod 2) (hp : 0 < D.width) (hparent : Nat.card (Normalized w) ≤ 2 ^ D.width)
    (hterms : ∀ d : ParentData Q, Admissible (c := f) w d →
      ∀ (i : Fin D.cycles.size) t, t ∈ D.cycleTerms i.val → t.Realizes e f d.action x (d.action ∘ w.generator))
    (hcount : Nat.card {k // ∀ r ∈ D.rows, keyEquation D.width r (packBinaryCoefficients x) k = 0} ≤
      feasibleKeyCount D.width D.rows (packBinaryCoefficients x)) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace (FreeGroup.lift (fun i => base hc (w.generator i))).ker) ≤
      dimension D.width D.rows (packBinaryCoefficients x) := by
  classical
  obtain ⟨v,hv⟩ := exists_base_generator_words hc w hn hz
  let pred (k : ZMod 2 × (Fin 4 → ZMod 2)) := ∀ r ∈ D.rows, keyEquation D.width r (packBinaryCoefficients x) k = 0
  have h := relation_finrank_le_of_feasible_parent_data hc w hn v (congrFun hv) pred (by
    intro d hd r hr
    obtain ⟨i, hi⟩ : ∃ i : Fin D.cycles.size, D.cycles[i.val]!.1 = r := by
      obtain ⟨entry,hem,hr'⟩ := List.mem_map.mp hr
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hem
      refine ⟨⟨i.val, by simp⟩, ?_⟩
      have heq : D.cycles[i.val]! = entry := by
        rw [getElem!_pos D.cycles i.val (by simp)]
        exact hi
      rw [heq,hr']
    have hb := bar_cycle_row w hd e he x (d.action ∘ w.generator) (D.cycleTerms i.val)
      (splitMask D.width D.cycles[i.val]!.1) (checked i) (hterms d hd i)
    rw [hi] at hb
    simpa only [splitMask_read, keyEquation, Fin.val_castSucc, show (4 : Fin 5).val = 4 from rfl] using hb)
    hparent (key_subspace_bound _ _ _ _ hcount) (by omega)
  rw [hv] at h
  exact h

end Erdos1160.CentralChild
