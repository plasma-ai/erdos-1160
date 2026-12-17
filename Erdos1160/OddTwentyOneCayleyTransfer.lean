module

public import Erdos1160.OddTwentyOneSmallSuborbit
public import Mathlib.GroupTheory.Complement

import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# Cayley digraphs from the degree-twenty-one Sylow coset action
-/

@[expose] public section

namespace Erdos1160

open Equiv MulAction
open scoped Pointwise

local instance oddTwentyOneCayleyTransferPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem mem_finRange_twenty_one_tail (i : Fin 21) :
    i ∈ (List.finRange 21).tail ↔ i ≠ 0 := by
  revert i
  decide +kernel

/-- A small suborbit is a Cayley connection set for the complementary Hall
subgroup. The induced permutation action preserves its adjacency. -/
theorem exists_small_cayley_action_with_transpose_of_odd_twenty_one
    {Q : Type*} [Group Q] [Finite Q] (P : Sylow 2 Q) (H : Subgroup Q)
    (hHP : H.IsComplement' P.toSubgroup) (e : Fin 21 ≃ H)
    (op : Fin 21 → Fin 21 → Fin 21) (he : ∀ s t, e (op s t) = e s * e t)
    (hzero : e 0 = 1)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (x : Q ⧸ P.toSubgroup) (hx : x ≠ ((1 : Q) : Q ⧸ P.toSubgroup)) :
    ∃ D : List (Fin 21), D.Sublist (List.finRange 21).tail ∧
      D.length = Nat.card (MulAction.orbit P.toSubgroup x) ∧
      ∃ f : Q →* Perm (Fin 21), Function.Injective f ∧
        (∀ p : P.toSubgroup, f (p : Q) 0 = 0) ∧
        (∀ g : Q, ∀ i j : Fin 21,
          (D.any fun d => op (f g i) d == f g j) = (D.any fun d => op i d == j)) ∧
        (∀ i j : Fin 21, f ((e i : H) : Q) j = op i j) ∧
        ((x, ((1 : Q) : Q ⧸ P.toSubgroup)) ∈
          MulAction.orbit Q (((1 : Q) : Q ⧸ P.toSubgroup), x) →
          (D.all fun i => D.any fun j => op i j == 0) = true) := by
  classical
  let X := Q ⧸ P.toSubgroup
  let o : X := (1 : Q)
  let w : Fin 21 ≃ X := e.trans hHP.leftQuotientEquiv.symm
  have hw (i : Fin 21) : w i = (((e i : H) : Q) : X) := rfl
  have h0 : w 0 = o := by rw [hw, hzero]; rfl
  have hop (i j : Fin 21) : w (op i j) = ((e i : H) : Q) • w j := by
    rw [hw, hw, he]
    rfl
  have hleft0 (i : Fin 21) : ((e i : H) : Q) • o = w i := by
    rw [← h0, ← hop]
    exact congrArg w (e.injective (by rw [he, hzero, mul_one]))
  have hbase : MulAction.stabilizer Q o = P.toSubgroup :=
    MulAction.stabilizer_quotient P.toSubgroup
  let R (a b : X) := ∃ g : Q, g • o = a ∧ g • x = b
  have hR (g : Q) (a b : X) : R (g • a) (g • b) ↔ R a b := by
    constructor
    · rintro ⟨k, hk₁, hk₂⟩
      exact ⟨g⁻¹ * k, by rw [mul_smul, hk₁, inv_smul_smul],
        by rw [mul_smul, hk₂, inv_smul_smul]⟩
    · rintro ⟨k, hk₁, hk₂⟩
      exact ⟨g * k, by rw [mul_smul, hk₁], by rw [mul_smul, hk₂]⟩
  have hRO (b : X) : R o b ↔ b ∈ MulAction.orbit P.toSubgroup x := by
    constructor
    · rintro ⟨g, hg, hb⟩
      have hgP : g ∈ P.toSubgroup := hbase ▸ MulAction.mem_stabilizer_iff.mpr hg
      exact ⟨⟨g, hgP⟩, hb⟩
    · rintro ⟨g, hg⟩
      exact ⟨(g : Q), MulAction.mem_stabilizer_iff.mp (hbase.symm ▸ g.property), hg⟩
  have hnot : ¬ R o o := by
    rintro ⟨g, hg, hgx⟩
    exact hx ((MulAction.toPermHom Q X g).injective (hgx.trans hg.symm))
  let S : Finset (Fin 21) := Finset.univ.filter fun i => R o (w i)
  have hS (i : Fin 21) : i ∈ S ↔ R o (w i) := by simp [S]
  have hS0 : 0 ∉ S := fun hs => hnot (h0 ▸ (hS 0).mp hs)
  have hcard : S.card = Nat.card (MulAction.orbit P.toSubgroup x) := by
    have h := Nat.card_congr (w.subtypeEquiv (fun i => (hS i).trans (hRO (w i))))
    simpa only [Nat.card_eq_fintype_card (α := S), Fintype.card_coe] using h
  let D := (List.finRange 21).tail.filter (fun i => decide (i ∈ S))
  have hsub : D.Sublist (List.finRange 21).tail := List.filter_sublist
  have hmem (i : Fin 21) : i ∈ D ↔ i ∈ S := by
    rw [List.mem_filter, mem_finRange_twenty_one_tail, decide_eq_true_eq]
    exact ⟨And.right, fun hi => ⟨fun h => hS0 (h ▸ hi), hi⟩⟩
  have hlen : D.length = S.card := by
    have hDS : D.toFinset = S := Finset.ext (fun i => List.mem_toFinset.trans (hmem i))
    have hnd : D.Nodup := (hsub.trans (List.tail_sublist _)).nodup (List.nodup_finRange _)
    rw [← List.toFinset_card_of_nodup hnd, hDS]
  have hD (i : Fin 21) : i ∈ D ↔ R o (w i) := (hmem i).trans (hS i)
  have hAdj (i j : Fin 21) : (D.any fun d => op i d == j) = true ↔ R (w i) (w j) := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨d, hd, hDij⟩
      have hmul : op i d = j := beq_iff_eq.mp hDij
      have h := (hR ((e i : H) : Q) o (w d)).mpr ((hD d).mp hd)
      rwa [hleft0, ← hop, hmul] at h
    · intro hij
      let g : Q := (e i : H)
      let d := w.symm (g⁻¹ • w j)
      have hd : w d = g⁻¹ • w j := w.apply_symm_apply _
      have hgi : g • o = w i := hleft0 i
      have hgj : g • w d = w j := by rw [hd, smul_inv_smul]
      exact ⟨d, (hD d).mpr ((hR g o (w d)).mp (by rwa [hgi, hgj])),
        beq_iff_eq.mpr (w.injective ((hop i d).trans hgj))⟩
  let f := w.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q X)
  have hPcore : P.toSubgroup.normalCore = ⊥ :=
    hcore _ inferInstance (P.isPGroup'.to_le P.normalCore_le)
  have hfaith : Function.Injective (MulAction.toPermHom Q X) :=
    (MonoidHom.ker_eq_bot_iff _).mp (P.toSubgroup.normalCore_eq_ker.symm.trans hPcore)
  have hf (g : Q) (i : Fin 21) : w (f g i) = g • w i := w.apply_symm_apply _
  refine ⟨D, hsub, hlen.trans hcard,
    f, w.symm.permCongrHom.injective.comp hfaith, ?_, ?_, ?_, ?_⟩
  · intro p
    apply w.injective
    rw [hf, h0]
    exact MulAction.mem_stabilizer_iff.mp (hbase.symm ▸ p.property)
  · intro g i j
    rw [Bool.eq_iff_iff, hAdj, hAdj, hf, hf, hR]
  · intro i j
    exact w.injective ((hf ((e i : H) : Q) j).trans (hop i j).symm)
  · rintro ⟨g, hg⟩
    have hgo : g • o = x := congrArg Prod.fst hg
    have hgx : g • x = o := congrArg Prod.snd hg
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨k, hko, hkx⟩ := (hD i).mp hi
    apply (hAdj i 0).mpr
    refine ⟨k * g, ?_, ?_⟩
    · rw [mul_smul, hgo, hkx]
    · rw [mul_smul, hgx, hko, h0]

end Erdos1160

/-- info: 'Erdos1160.exists_small_cayley_action_with_transpose_of_odd_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_small_cayley_action_with_transpose_of_odd_twenty_one
