module

public import Erdos1160.NormalThreeTwoPowerMarkedCover
public import Mathlib.GroupTheory.Rank

import Erdos1160.DihedralBinaryKernelCount

/-!
# Rank bounds for normal Sylow-three extensions

A binary character is determined by its values on a minimal generating set.
Counting the marked complements rank by rank bounds the extensions.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A homomorphism is determined by its values on a generating set of minimum size. -/
theorem card_monoidHom_le_card_pow_rank (P A : Type*) [Group P] [Finite P]
    [Group A] [Finite A] :
    Nat.card (P →* A) ≤ Nat.card A ^ Group.rank P := by
  classical
  obtain ⟨S, hcard, hgen⟩ := Group.rank_spec P
  let restrict (f : P →* A) (x : S) := f x
  have hinj : Function.Injective restrict := by
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hgen fun x hx => congrFun h ⟨x, hx⟩
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hcard]
    using Nat.card_le_card_of_injective restrict hinj

/-- A group of rank `d` has at most `2 ^ d` binary characters. -/
theorem card_binary_characters_le_two_pow_rank (P : Type*) [Group P] [Finite P] :
    Nat.card (P →* CentralTwo) ≤ 2 ^ Group.rank P := by
  have hTwo : Nat.card CentralTwo = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  simpa only [hTwo] using card_monoidHom_le_card_pow_rank P CentralTwo

/-- Each complement class satisfying `R` contributes at most `2 ^ d`
normal Sylow-three extensions when it has rank `d`. -/
theorem normal_three_two_power_classes_le_sum_rank_of_complements (a : ℕ)
    (R : FiniteGrp.{0} → Prop) :
    gWith (HasNormalThreeWithComplement R) (3 * 2 ^ a) ≤
      ∑ d : Fin (a + 1), 2 ^ d.val * gWith (fun P => Group.rank P = d.val ∧ R P) (2 ^ a) := by
  classical
  let C (d : Fin (a + 1)) := classesWith (fun P => Group.rank P = d.val ∧ R P) (2 ^ a)
  let (d : Fin (a + 1)) : Finite (C d) := (classesWith_finite _ _).to_subtype
  let (d : Fin (a + 1)) : Fintype (C d) := Fintype.ofFinite _
  let P (d : Fin (a + 1)) (c : C d) : FiniteGrp.{0} := c.property.choose
  have hP (d : Fin (a + 1)) (c : C d) : Group.rank (P d c) = d.val :=
    c.property.choose_spec.1.2.1
  have hcls (d : Fin (a + 1)) (c : C d) : cls (P d c) = c.val :=
    c.property.choose_spec.2
  let (d : Fin (a + 1)) (c : C d) : Finite (P d c →* CentralTwo) :=
    Finite.of_injective (fun f : P d c →* CentralTwo => (f : P d c → CentralTwo))
      DFunLike.coe_injective
  let I := Σ d : Fin (a + 1), Σ c : C d, P d c →* CentralTwo
  let M (i : I) : FiniteGrp.{0} := P i.1 i.2.1
  let mark (i : I) : M i →* CentralTwo := i.2.2
  have hcover : ∀ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ a → R Q →
      ∀ χ : Q →* CentralTwo, ∃ i, ∃ e : Q ≃* M i, ∀ x, mark i (e x) = χ x := by
    intro Q hQ hR χ
    let d : Fin (a + 1) := ⟨Group.rank Q, Nat.lt_succ_of_le (rank_le_of_card_two_pow Q hQ)⟩
    let c : C d := ⟨cls Q, Q, ⟨hQ, rfl, hR⟩, rfl⟩
    obtain ⟨e⟩ := (cls_eq_iff Q (P d c)).1 (hcls d c).symm
    let j := χ.comp e.symm.toMonoidHom
    exact ⟨⟨d, c, j⟩, e, fun x => congrArg χ (e.symm_apply_apply x)⟩
  calc
    _ ≤ Nat.card I := by
      let e := Finite.equivFin I
      rw [← Nat.card_fin (Nat.card I)]
      apply normal_three_two_power_classes_le_of_restricted_marked_cover R
        (fun j => M (e.symm j)) (fun j => mark (e.symm j))
      intro Q hQ hR χ
      obtain ⟨i, f, hf⟩ := hcover Q hQ hR χ
      let covered (j : I) := ∃ f : Q ≃* M j, ∀ x, mark j (f x) = χ x
      exact ⟨e i, (congrArg covered (e.symm_apply_apply i)).mpr ⟨f, hf⟩⟩
    _ = ∑ d : Fin (a + 1), ∑ c : C d, Nat.card (P d c →* CentralTwo) := by
      simp only [I, Nat.card_sigma]
    _ ≤ ∑ d : Fin (a + 1), ∑ _ : C d, 2 ^ d.val := by
      apply Finset.sum_le_sum
      intro d _
      exact Finset.sum_le_sum fun c _ => by
        simpa only [hP d c] using card_binary_characters_le_two_pow_rank (P d c)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rfl

/-- Each complement class of rank `d` gives at most `2 ^ d` groups
with a normal Sylow three subgroup. -/
theorem normal_three_two_power_classes_le_sum_rank (a : ℕ) :
    gWith HasNormalThree (3 * 2 ^ a) ≤
      ∑ d : Fin (a + 1), 2 ^ d.val * gWith (fun P => Group.rank P = d.val) (2 ^ a) := by
  have hsub : classesWith HasNormalThree (3 * 2 ^ a) ⊆
      classesWith (HasNormalThreeWithComplement (fun _ => True)) (3 * 2 ^ a) := by
    rintro _ ⟨G, ⟨hG, hthree⟩, rfl⟩
    exact ⟨G, ⟨hG, hasNormalThree_with_complement hG hthree⟩, rfl⟩
  refine (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans ?_
  change gWith (HasNormalThreeWithComplement (fun _ => True)) (3 * 2 ^ a) ≤ _
  simpa only [and_true] using
    normal_three_two_power_classes_le_sum_rank_of_complements a (fun _ => True)

end Erdos1160

/-- info: 'Erdos1160.normal_three_two_power_classes_le_sum_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_two_power_classes_le_sum_rank
