module

public import Erdos1160.SmallPermutationChiefFactorCount

import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Counts from faithful permutation actions on an admissible number of points

Every action whose permutation target has order at most the square of the
source order extends to an action at the largest admissible degree by
fixing the added points. Apply the fixed-degree count to that single target.
-/

@[expose] public section

namespace Erdos1160

/-- The group embeds in a permutation group of order at most the square
of its own order. -/
def HasSmallFaithfulPermutationAction (E : FiniteGrp.{0}) : Prop :=
  ∃ k : ℕ, k.factorial ≤ (Nat.card E) ^ 2 ∧
    ∃ f : E →* Equiv.Perm (Fin k), Function.Injective f

private def largestSmallPermutationDegree (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k.factorial ≤ n ^ 2) (n ^ 2)

private theorem le_largestSmallPermutationDegree {n k : ℕ} (hk : k.factorial ≤ n ^ 2) :
    k ≤ largestSmallPermutationDegree n :=
  Nat.le_findGreatest ((Nat.self_le_factorial k).trans hk) hk

private theorem largestSmallPermutationDegree_factorial_le {n : ℕ} (hn : 0 < n) :
    (largestSmallPermutationDegree n).factorial ≤ n ^ 2 := by
  exact Nat.findGreatest_spec (P := fun k => k.factorial ≤ n ^ 2) (m := 0) (Nat.zero_le _) (by
    rw [Nat.factorial_zero]
    exact Nat.succ_le_of_lt (pow_pos hn 2))

/-- A group isomorphism transports an admissible faithful permutation action. -/
theorem hasSmallFaithfulPermutationAction_mulEquiv_iff (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasSmallFaithfulPermutationAction E ↔ HasSmallFaithfulPermutationAction F := by
  have transfer {A B : FiniteGrp.{0}} (u : A ≃* B) (h : HasSmallFaithfulPermutationAction A) :
      HasSmallFaithfulPermutationAction B := by
    obtain ⟨k, hk, f, hf⟩ := h
    exact ⟨k, Nat.card_congr u.toEquiv ▸ hk, f.comp u.symm.toMonoidHom,
      hf.comp u.symm.injective⟩
  exact ⟨transfer e, transfer e.symm⟩

/-- The chief-factor envelope bounds the classes admitting any admissible
faithful permutation action. -/
theorem gWith_small_faithful_permutation_action_le_chiefFactorEnvelope (n : ℕ) (hn : 0 < n) :
    gWith HasSmallFaithfulPermutationAction n ≤ chiefFactorEnvelope n := by
  let K := largestSmallPermutationDegree n
  let P (E : FiniteGrp.{0}) := ∃ f : E →* Equiv.Perm (Fin K), Function.Injective f
  have hcover : classesWith HasSmallFaithfulPermutationAction n ⊆ classesWith P n := by
    apply Set.image_mono
    rintro E ⟨hE, k, hk, f, hf⟩
    have hk' : k.factorial ≤ n ^ 2 := hE ▸ hk
    let j : Fin k ↪ Fin K := Fin.castLEEmb (le_largestSmallPermutationDegree hk')
    exact ⟨hE, (Equiv.Perm.viaEmbeddingHom j).comp f,
      (Equiv.Perm.viaEmbeddingHom_injective j).comp hf⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (gWith_of_embeds_perm_le_chiefFactorEnvelope (largestSmallPermutationDegree_factorial_le hn))

end Erdos1160

/-- info: 'Erdos1160.gWith_small_faithful_permutation_action_le_chiefFactorEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_small_faithful_permutation_action_le_chiefFactorEnvelope
