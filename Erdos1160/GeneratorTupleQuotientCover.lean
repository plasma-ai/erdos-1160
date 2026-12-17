module

public import Erdos1160.Classes
public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Rank

/-!
# Finite class covers by generator tuples
-/

@[expose] public section

namespace Erdos1160

/-- The images of a padded generating tuple determine the isomorphism class
of a group embedded in a fixed finite target. -/
theorem gWith_of_embeds_rank_le (D : Type) [Group D] [Finite D] (n d : ℕ) :
    gWith (fun G => (∃ f : G →* D, Function.Injective f) ∧ Group.rank G ≤ d) n ≤
      Nat.card D ^ d := by
  classical
  let model (t : Fin d → D) := cls (FiniteGrp.of (Subgroup.closure (Set.range t)))
  have hcover : classesWith (fun G => (∃ f : G →* D, Function.Injective f) ∧
      Group.rank G ≤ d) n ⊆ Set.range model := by
    rintro c ⟨G, ⟨_, ⟨f, hf⟩, hrank⟩, hcls⟩
    obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
    have hcard : Nat.card S = Group.rank G := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hS
    let i : S ↪ Fin d := (Finite.equivFin S).toEmbedding.trans (Fin.castLEEmb (hcard ▸ hrank))
    let q : Fin d → G := Function.extend i Subtype.val fun _ => 1
    have hq : Subgroup.closure (Set.range q) = ⊤ := by
      apply top_unique
      rw [← hgen]
      apply Subgroup.closure_mono
      intro x hx
      exact ⟨i ⟨x, hx⟩, i.injective.extend_apply Subtype.val (fun _ => 1) ⟨x, hx⟩⟩
    have himage : Subgroup.closure (Set.range (f ∘ q)) = f.range := by
      rw [Set.range_comp, ← MonoidHom.map_closure, hq, Subgroup.map_top]
    have e : Subgroup.closure (Set.range (f ∘ q)) ≃* G :=
      himage.symm ▸ (MonoidHom.ofInjective hf).symm
    exact ⟨f ∘ q, ((cls_eq_iff _ _).2 ⟨e⟩).trans hcls⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Fin d → D) :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := model))
    _ = _ := by rw [Nat.card_fun, Nat.card_fin]

/-- At degree `k`, a permutation target has order `k.factorial`. -/
theorem gWith_of_embeds_perm_rank_le (k n d : ℕ) :
    gWith (fun G => (∃ f : G →* Equiv.Perm (Fin k), Function.Injective f) ∧
      Group.rank G ≤ d) n ≤ k.factorial ^ d := by
  simpa only [Nat.card_perm, Nat.card_fin] using
    gWith_of_embeds_rank_le (Equiv.Perm (Fin k)) n d

end Erdos1160

/-- info: 'Erdos1160.gWith_of_embeds_perm_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_of_embeds_perm_rank_le
