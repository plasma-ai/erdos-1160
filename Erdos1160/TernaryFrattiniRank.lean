module

public import Erdos1160.TernaryFrattini
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem ternary_closure_eq_top_iff_span_eq_top {d : ℕ}
    (s : Set (Multiplicative (Fin d → ZMod 3))) :
    Subgroup.closure s = ⊤ ↔ Submodule.span (ZMod 3) (Multiplicative.toAdd '' s) = ⊤ := by
  let V := Fin d → ZMod 3
  let S := Subgroup.closure s
  let L := Submodule.span (ZMod 3) (Multiplicative.toAdd '' s)
  constructor
  · intro h
    have hle : S ≤ L.toAddSubgroup.toSubgroup := by
      change Subgroup.closure s ≤ L.toAddSubgroup.toSubgroup
      rw [Subgroup.closure_le]
      intro x hx
      change Multiplicative.toAdd x ∈ L
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    apply top_unique
    intro y _
    apply hle
    change Multiplicative.ofAdd y ∈ Subgroup.closure s
    rw [h]
    exact Subgroup.mem_top _
  · intro h
    let W : Submodule (ZMod 3) V := AddSubgroup.toZModSubmodule 3 (Subgroup.toAddSubgroup' S)
    have hle : L ≤ W := Submodule.span_le.mpr (by
      rintro _ ⟨x, hx, rfl⟩
      change Multiplicative.ofAdd (Multiplicative.toAdd x) ∈ Subgroup.closure s
      exact Subgroup.subset_closure hx)
    apply top_unique
    intro x _
    apply hle
    change Multiplicative.toAdd x ∈ Submodule.span (ZMod 3) (Multiplicative.toAdd '' s)
    rw [h]
    exact Submodule.mem_top

/-- The elementary abelian ternary group on `d` coordinates has generator rank `d`. -/
theorem rank_ternary_coordinates (d : ℕ) : Group.rank (Multiplicative (Fin d → ZMod 3)) = d := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let V := Fin d → ZMod 3
  let v (i : Fin d) := Multiplicative.ofAdd (Pi.basisFun (ZMod 3) (Fin d) i)
  refine le_antisymm ?_ ?_
  · let s := Finset.univ.image v
    have hgen : Subgroup.closure (s : Set (Multiplicative V)) = ⊤ := by
      apply (ternary_closure_eq_top_iff_span_eq_top _).mpr
      have hs : Multiplicative.toAdd '' (s : Set (Multiplicative V)) =
          Set.range (Pi.basisFun (ZMod 3) (Fin d)) := by
        ext x
        simp [s, v]
      rw [hs, (Pi.basisFun (ZMod 3) (Fin d)).span_eq]
    exact (Group.rank_le hgen).trans (Finset.card_image_le.trans_eq (by simp))
  · obtain ⟨s, hs, hgen⟩ := Group.rank_spec (Multiplicative V)
    let t := s.image Multiplicative.toAdd
    have hspan : Submodule.span (ZMod 3) (t : Set V) = ⊤ := by
      rw [show (t : Set V) = Multiplicative.toAdd '' (s : Set (Multiplicative V)) by simp [t]]
      exact (ternary_closure_eq_top_iff_span_eq_top _).mp hgen
    have h := finrank_span_finset_le_card (R := ZMod 3) t
    change Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (t : Set V)) ≤ t.card at h
    rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      show t.card = s.card from Finset.card_image_of_injective _ Multiplicative.toAdd.injective,
      hs] at h
    exact h

/-- The ternary Frattini dimension equals the generator rank. -/
theorem frattini_ternary_coordinates_rank {P : Type*} [Group P] [Finite P] (hP : IsPGroup 3 P) :
    Nonempty ((P ⧸ frattini P) ≃* Multiplicative (Fin (Group.rank P) → ZMod 3)) := by
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates hP
  have hr : Group.rank P = d := (rank_eq_rank_quotient_of_le_frattini (frattini P) le_rfl).trans
    ((Group.rank_congr e).trans (rank_ternary_coordinates d))
  subst d
  exact ⟨e⟩

/-- An order-twenty-seven group outside the elementary abelian class has rank at most two. -/
theorem rank_order_twenty_seven_le_two {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 27) (hE : ¬ Nonempty (P ≃* Multiplicative (Fin 3 → ZMod 3))) :
    Group.rank P ≤ 2 := by
  have h3 : IsPGroup 3 P := IsPGroup.of_card (n := 3) hP
  obtain ⟨e⟩ := frattini_ternary_coordinates_rank h3
  obtain ⟨hd, hre⟩ := order_twenty_seven_frattini_dimension hP e
  have hne : Group.rank P ≠ 3 := fun h => hE (hre h)
  omega

/-- The ternary general linear groups of ranks zero and one have order at most two. -/
theorem card_ternary_gl_le_two_of_dim_le_one (d : ℕ) (hd : d ≤ 1) :
    Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod 3)) ≤ 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
  interval_cases d <;> decide +kernel

end Erdos1160

/-- info: 'Erdos1160.rank_order_twenty_seven_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_order_twenty_seven_le_two

/-- info: 'Erdos1160.card_ternary_gl_le_two_of_dim_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_ternary_gl_le_two_of_dim_le_one
