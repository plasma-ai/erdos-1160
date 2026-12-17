module

public import Erdos1160.NormalThreeRankCount

import Erdos1160.DihedralBinaryKernelCount

/-!
# Refining the normal Sylow-three count by complement rank

A marked cover handles selected ranks of the complement. The other ranks use
the character bound for each isomorphism class.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- Count normal Sylow-three extensions using a marked cover on the selected
complement ranks and the ordinary rank bound elsewhere. -/
theorem normal_three_two_power_classes_le_marked_add_sum_rank {I : Type} [Finite I]
    (a : ℕ) (R : Finset (Fin (a + 1)))
    (M : I → FiniteGrp.{0}) (mark : ∀ i, M i →* CentralTwo)
    (hcover : ∀ (P : Type) [Group P] [Finite P], Nat.card P = 2 ^ a →
      ∀ (φ : P →* CentralTwo) (d : Fin (a + 1)), d ∈ R → Group.rank P = d.val →
        ∃ i, ∃ e : P ≃* M i, ∀ x, mark i (e x) = φ x) :
    gWith HasNormalThree (3 * 2 ^ a) ≤ Nat.card I +
      ∑ d ∈ univ.filter (fun d => d ∉ R),
        2 ^ d.val * gWith (fun P => Group.rank P = d.val) (2 ^ a) := by
  classical
  let U := univ.filter (fun d : Fin (a + 1) => d ∉ R)
  let C (d : Fin (a + 1)) := classesWith (fun P => Group.rank P = d.val) (2 ^ a)
  let (d : Fin (a + 1)) : Finite (C d) := (classesWith_finite _ _).to_subtype
  let (d : Fin (a + 1)) : Fintype (C d) := Fintype.ofFinite _
  let P (d : Fin (a + 1)) (c : C d) : FiniteGrp.{0} := c.property.choose
  have hP (d : Fin (a + 1)) (c : C d) : Group.rank (P d c) = d.val :=
    c.property.choose_spec.1.2
  have hcls (d : Fin (a + 1)) (c : C d) : cls (P d c) = c.val :=
    c.property.choose_spec.2
  let (d : Fin (a + 1)) (c : C d) : Finite (P d c →* CentralTwo) :=
    Finite.of_injective (fun f : P d c →* CentralTwo => (f : P d c → CentralTwo))
      DFunLike.coe_injective
  let J := Σ d : U, Σ c : C d.val, P d.val c →* CentralTwo
  let M' : I ⊕ J → FiniteGrp.{0}
    | .inl i => M i
    | .inr j => P j.1.val j.2.1
  let mark' : ∀ j, M' j →* CentralTwo
    | .inl i => mark i
    | .inr j => j.2.2
  have hcover' : ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q = 2 ^ a →
      ∀ χ : Q →* CentralTwo, ∃ j, ∃ e : Q ≃* M' j, ∀ x, mark' j (e x) = χ x := by
    intro Q _ _ hQ χ
    let d : Fin (a + 1) := ⟨Group.rank Q, Nat.lt_succ_of_le (rank_le_of_card_two_pow Q hQ)⟩
    by_cases hd : d ∈ R
    · obtain ⟨i, e, he⟩ := hcover Q hQ χ d hd rfl
      exact ⟨Sum.inl i, e, he⟩
    · let t : U := ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
      let c : C t.val := ⟨cls (FiniteGrp.of Q), FiniteGrp.of Q, ⟨hQ, rfl⟩, rfl⟩
      obtain ⟨e⟩ := (cls_eq_iff (FiniteGrp.of Q) (P t.val c)).1 (hcls t.val c).symm
      let j := χ.comp e.symm.toMonoidHom
      exact ⟨Sum.inr ⟨t, c, j⟩, e, fun x => congrArg χ (e.symm_apply_apply x)⟩
  calc
    _ ≤ Nat.card (I ⊕ J) := by
      let e := Finite.equivFin (I ⊕ J)
      rw [← Nat.card_fin (Nat.card (I ⊕ J))]
      apply normal_three_two_power_classes_le_of_marked_cover
        (fun j => M' (e.symm j)) (fun j => mark' (e.symm j))
      intro Q _ _ hQ χ
      obtain ⟨i, f, hf⟩ := hcover' Q hQ χ
      let covered (j : I ⊕ J) := ∃ f : Q ≃* M' j, ∀ x, mark' j (f x) = χ x
      exact ⟨e i, (congrArg covered (e.symm_apply_apply i)).mpr ⟨f, hf⟩⟩
    _ = Nat.card I + ∑ d : U, ∑ c : C d.val, Nat.card (P d.val c →* CentralTwo) := by
      simp only [Nat.card_sum, J, Nat.card_sigma]
    _ ≤ Nat.card I + ∑ d : U, ∑ _ : C d.val, 2 ^ d.val.val := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro c _
      simpa only [hP d.val c] using card_binary_characters_le_two_pow_rank (P d.val c)
    _ = _ := by
      congr 1
      rw [Finset.sum_coe_sort U (fun d => ∑ _ : C d, 2 ^ d.val)]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rfl

end Erdos1160

/-- info: 'Erdos1160.normal_three_two_power_classes_le_marked_add_sum_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_two_power_classes_le_marked_add_sum_rank
