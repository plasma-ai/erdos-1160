module

public import Erdos1160.BoundedOrbitCosets
public import Erdos1160.DihedralFourteenActionModels
import all Erdos1160.DihedralFourteenActionModels
import Mathlib.Tactic.FinCases

/-! # Dihedral actions of order fourteen in bounded degree -/

@[expose] public section

open Equiv Subgroup MulAction
open Erdos1160.DihedralFourteenModels (K Space conjugate_stabilizer space_card)

namespace Erdos1160.DihedralSevenBoundedActions

local notation "D" => DihedralGroup 7

abbrev Shape (d : ℕ) := {v : Fin (d+1) × Fin (d/2+1) × Fin (d/7+1) × Fin (d/14+1) //
  v.1.val + 2 * v.2.1.val + 7 * v.2.2.1.val + 14 * v.2.2.2.val = d}

private def counts {d : ℕ} (p : Shape d) : Fin 4 → ℕ :=
  ![p.val.1.val, p.val.2.1.val, p.val.2.2.1.val, p.val.2.2.2.val]

private noncomputable def labels {d : ℕ} (p : Shape d) : Space (counts p) ≃ Fin d :=
  (Finite.equivFin _).trans (finCongr ((space_card _).trans p.property))

/-- The image of the canonical coset action of the four prescribed orbit sizes. -/
@[no_expose] noncomputable def model {d : ℕ} (p : Shape d) : Subgroup (Perm (Fin d)) := by
  exact ((labels p).permCongrHom.toMonoidHom.comp (toPermHom D (Space (counts p)))).range

theorem exists_model {d : ℕ} (f : D →* Perm (Fin d)) :
    ∃ (p : Shape d) (e : Perm (Fin d)), f.range.map e.permCongrHom.toMonoidHom = model p := by
  classical
  let X := Fin d
  let : MulAction D X := MulAction.compHom X f
  let Ω := orbitRel.Quotient D X
  have hΩ : Nat.card Ω ≤ d := (Nat.card_le_card_of_surjective (Quotient.mk'' : X → Ω)
    Quotient.mk''_surjective).trans_eq (Nat.card_fin d)
  have pick (o : Ω) : ∃ (i : Fin 4) (x : X), Quotient.mk'' x = o ∧ K i = stabilizer D x := by
    obtain ⟨i,g,hg⟩ := conjugate_stabilizer (stabilizer D o.out)
    refine ⟨i,g • o.out,orbitRel.Quotient.quotient_smul_eq.trans (Quotient.out_eq' o),?_⟩
    rw [stabilizer_smul_eq_stabilizer_map_conj, hg]
  obtain ⟨v,u,hu⟩ := exists_bounded_orbit_cosets K hΩ pick
  let n (i : Fin 4) := (v i).val
  have ht := (space_card n).symm.trans ((Nat.card_congr u).trans (Nat.card_fin d))
  let p : Shape d := ⟨(⟨n 0, by omega⟩, ⟨n 1, by omega⟩, ⟨n 2, by omega⟩, ⟨n 3, by omega⟩), ht⟩
  have hn : counts p = n := by funext i; fin_cases i <;> rfl
  have hex : ∃ v : Space (counts p) ≃ X, ∀ (g : D) y, v (g • y) = g • v y := by
    rw [hn]
    exact ⟨u, hu⟩
  obtain ⟨v, hv⟩ := hex
  let a := v.symm.trans (labels p)
  have hconj (g : D) : a.permCongrHom (f g) =
      (labels p).permCongrHom (toPermHom D (Space (counts p)) g) := by
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := (labels p).surjective x
    change labels p (v.symm (f g (v ((labels p).symm (labels p y))))) =
      labels p (g • ((labels p).symm (labels p y)))
    rw [(labels p).symm_apply_apply]
    change labels p (v.symm (g • v y)) = labels p (g • y)
    rw [← hv, v.symm_apply_apply]
  refine ⟨p, a, ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨g,rfl⟩, rfl⟩
    exact ⟨g, (hconj g).symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨f g, ⟨g,rfl⟩, hconj g⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem card_shapes_thirty_five : Nat.card (Shape 35) = 86 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end Erdos1160.DihedralSevenBoundedActions
