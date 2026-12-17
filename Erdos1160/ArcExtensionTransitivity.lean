module

public import Erdos1160.ArcStabilizerPropagation
public import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Set.Card

/-! # Extending a transitive action on arcs by one edge -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

/-- A nontrivial three-group stabilizer in a transitive arc action moves a
successor. Its orbit then exhausts the three available continuations. -/
theorem transitive_on_shifts_of_three_group_stabilizers
    {G V A : Type*} [Group G] [Finite G] [MulAction G V] [FaithfulSMul G V]
    [MulAction G A] [IsPretransitive G A] [Finite A]
    (graph : SimpleGraph V) (connected : graph.Preconnected)
    (last previous : A → V) (step : A → A → Prop)
    (last_smul : ∀ (g : G) a, last (g • a) = g • last a)
    (step_smul : ∀ (g : G) a b, step a b → step (g • a) (g • b))
    (hnext : ∀ a v, graph.Adj (last a) v → v ≠ previous a →
      ∃ b, step a b ∧ last b = v)
    (hprev : ∀ a, ∃ b, step b a ∧ last b = previous a)
    (hthree : ∀ a, ({b | step a b} : Set A).ncard = 3)
    (hgroup : ∀ a : A, IsPGroup 3 (stabilizer G a))
    (a₀ : A) (hne : stabilizer G a₀ ≠ ⊥) :
    ∀ a b a' b', step a b → step a' b' →
      ∃ g : G, g • a = a' ∧ g • b = b' := by
  classical
  have hcard (a b : A) : Nat.card (stabilizer G a) = Nat.card (stabilizer G b) := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G a b
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact (card_map_of_injective (MulAut.conj g).injective).symm
  have moved : ∃ a b, step a b ∧ ∃ g : stabilizer G a, (g : G) • b ≠ b := by
    by_contra! none
    apply hne
    apply stabilizer_eq_bot_of_trivial_forward_action graph connected last previous step
      (stabilizer G) hcard (fun a g hg => ?_) hnext hprev (fun a b hab g hg => ?_) a₀
    · rw [← last_smul, mem_stabilizer_iff.mp hg]
    · exact mem_stabilizer_iff.mpr (none a b hab ⟨g, hg⟩)
  obtain ⟨a, b, hab, g, hg⟩ := moved
  let K := stabilizer G a
  let O := orbit K b
  have hsub : O ⊆ {w | step a w} := by
    rintro _ ⟨u, rfl⟩
    exact (mem_stabilizer_iff.mp u.property) ▸ step_smul (u : G) a b hab
  have hlo : 1 < Nat.card O := by
    have : Nontrivial O := ⟨⟨⟨(g : G) • b, ⟨g, rfl⟩⟩, ⟨b, mem_orbit_self b⟩,
      fun he => hg (congrArg Subtype.val he)⟩⟩
    exact Finite.one_lt_card
  have hhi : O.ncard ≤ 3 := (Set.ncard_le_ncard hsub).trans_eq (hthree a)
  obtain ⟨k, hk⟩ := (hgroup a).card_orbit b
  have hO : O.ncard = 3 := by
    change Nat.card O = 3
    change Nat.card O ≤ 3 at hhi
    change Nat.card O = 3 ^ k at hk
    cases k with
    | zero => simp [hk] at hlo
    | succ k => rw [pow_succ] at hk; omega
  have hfull : O = {w | step a w} :=
    Set.eq_of_subset_of_ncard_le hsub ((hthree a).trans hO.symm).le
  have trans (x y : A) (hxy : step x y) : ∃ v : G, v • a = x ∧ v • b = y := by
    obtain ⟨u, rfl⟩ := exists_smul_eq G a x
    have hy : step a (u⁻¹ • y) := by simpa using step_smul u⁻¹ _ _ hxy
    have hmem : u⁻¹ • y ∈ O := by rw [hfull]; exact hy
    obtain ⟨w, hw⟩ := hmem
    refine ⟨u * w.val, ?_, ?_⟩
    · rw [mul_smul, mem_stabilizer_iff.mp w.property]
    · change w.val • b = u⁻¹ • y at hw
      rw [mul_smul, hw, smul_inv_smul]
  intro x y x' y' hxy hxy'
  obtain ⟨u, rfl, rfl⟩ := trans x y hxy
  obtain ⟨v, rfl, rfl⟩ := trans x' y' hxy'
  exact ⟨v * u⁻¹, by simp [mul_smul], by simp [mul_smul]⟩

end Erdos1160.Order25920
