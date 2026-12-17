module

public import Erdos1160.DihedralSevenBoundedActions
public import Erdos1160.Order5616Involutions
public import Erdos1160.Classes
import all Erdos1160.Order2520MoverGeneration

/-! # Counting simple groups with a maximal dihedral subgroup of order fourteen -/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

open DihedralSevenBoundedActions

private abbrev HasDihedralMark (d : ℕ) (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ (∃ f : G →* Perm (Fin d), Function.Injective f) ∧
    ∃ H : Subgroup G, IsCoatom H ∧ Nonempty (DihedralGroup 7 ≃* H)

private theorem exists_dihedral_model_and_mover {d : ℕ} (G : FiniteGrp.{0}) (hG : HasDihedralMark d G) :
    ∃ (s : Shape d) (t : Order5616.Involution d), Nonempty (G ≃* ↥(model s ⊔ zpowers t.val)) := by
  classical
  obtain ⟨hs, ⟨f, hf⟩, H, hH, ⟨b⟩⟩ := hG
  let : IsSimpleGroup G := hs
  let v := (f.comp H.subtype).comp b.toMonoidHom
  have hv : v.range = H.map f := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨b x, (b x).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨b.symm ⟨x,hx⟩, by change f (b (b.symm ⟨x,hx⟩)) = f x; rw [b.apply_symm_apply]⟩
  obtain ⟨s, e, he⟩ := DihedralSevenBoundedActions.exists_model v
  let F := e.permCongrHom.toMonoidHom.comp f
  have hF : Function.Injective F := e.permCongrHom.injective.comp hf
  have hmodel : H.map F = model s := by
    rw [hv, Subgroup.map_map] at he
    exact he
  let a := b (DihedralGroup.sr 0)
  have ha : orderOf (a : G) = 2 := (Subgroup.orderOf_coe a).trans
    ((b.orderOf_eq _).trans (DihedralGroup.orderOf_sr _))
  obtain ⟨u, hu, hout⟩ := Order2520.exists_involution_outside H hH.1 (a : G) ha
  have hgen : H ⊔ zpowers u = ⊤ := hH.2 _ (lt_of_le_of_ne le_sup_left fun h => hout (by
    rw [h]
    exact (show zpowers u ≤ H ⊔ zpowers u from le_sup_right) (mem_zpowers u)))
  let t : Order5616.Involution d := ⟨F u, by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]⟩
  have hr : F.range = model s ⊔ zpowers t.val := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hmodel, MonoidHom.map_zpowers]
  exact ⟨s, t, ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr hr)⟩⟩

theorem gWith_maximal_dihedral_seven_degree_le (n d : ℕ) :
    gWith (fun G => IsSimpleGroup G ∧ (∃ f : G →* Perm (Fin d), Function.Injective f) ∧
      (∃ H : Subgroup G, IsCoatom H ∧ Nonempty (DihedralGroup 7 ≃* H))) n ≤
      Nat.card (Shape d) * Order5616.involutionBudget d := by
  classical
  let f (z : Shape d × Order5616.Involution d) := cls (FiniteGrp.of ↥(model z.1 ⊔ zpowers z.2.val))
  have hcov : classesWith (HasDihedralMark d) n ⊆ Set.range f := by
    rintro _ ⟨G, ⟨_, h⟩, rfl⟩
    obtain ⟨s,t,he⟩ := exists_dihedral_model_and_mover G h
    exact ⟨⟨s,t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  calc
    _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hcov (Set.finite_range _)
    _ ≤ Nat.card (Shape d × Order5616.Involution d) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = Nat.card (Shape d) * Nat.card (Order5616.Involution d) := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Order5616.card_involution_le d)

theorem gWith_maximal_dihedral_seven_small_action_le (n : ℕ) :
    gWith (fun G => IsSimpleGroup G ∧ (∃ f : G →* Perm (Fin 35), Function.Injective f) ∧
      (∃ H : Subgroup G, IsCoatom H ∧ Nonempty (DihedralGroup 7 ≃* H))) n ≤
      484638464739065067821056 := by
  exact (gWith_maximal_dihedral_seven_degree_le n 35).trans_eq (by
    rw [card_shapes_thirty_five]
    decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_maximal_dihedral_seven_small_action_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_maximal_dihedral_seven_small_action_le
