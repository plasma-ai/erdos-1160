module

public import Erdos1160.PointedPermutationGeneratorCount

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

theorem pointed_generator_model_of_action {G : FiniteGrp.{0}} {X R : Type} [Finite X] [Group R]
    (P : Subgroup G) (u : R ≃* P) (x : X) (ρ : G →* Perm X) (hρ : Function.Injective ρ)
    (htrans : ∀ y, ∃ g, ρ g x = y) (hfix : ∀ g : P, ρ g x = x)
    (hfree : ∀ y ≠ x, ∃ g : P, ρ g y ≠ y) {d q : ℕ} (hX : Nat.card X = d + 1)
    (v : G) (hv : orderOf v = q) (hgen : P ⊔ zpowers v = ⊤) :
    HasPointedGeneratorModel R (Fin d) q G := by
  classical
  let Y := {y : X // y ≠ x}
  have hY : Nat.card Y = d := by
    have h := Nat.card_congr (Equiv.optionSubtypeNe x)
    change Nat.card (Option Y) = Nat.card X at h
    rw [Finite.card_option, hX] at h
    omega
  let e := (Finite.equivFin Y).trans (finCongr hY)
  let c : Option (Fin d) ≃ X := e.symm.optionCongr.trans (Equiv.optionSubtypeNe x)
  let j := c.symm.permCongrHom.toMonoidHom.comp ρ
  have hj : Function.Injective j := c.symm.permCongrHom.injective.comp hρ
  let b : R →* Perm Y :=
    { toFun g := (ρ (u g : G)).subtypePermOfFintype (fun y (hy : y ≠ x) he => hy ((ρ (u g : G)).injective (he.trans (hfix (u g)).symm)))
      map_one' := by
        apply Equiv.ext
        intro y
        apply Subtype.ext
        change ρ (u 1 : G) y.val = y.val
        rw [map_one, Subgroup.coe_one, map_one]
        rfl
      map_mul' g h := by
        apply Equiv.ext
        intro y
        apply Subtype.ext
        change ρ (u (g * h) : G) y.val = ρ (u g : G) (ρ (u h : G) y.val)
        rw [map_mul, Subgroup.coe_mul, map_mul]
        rfl }
  let a := e.permCongrHom.toMonoidHom.comp b
  have ha (y : Fin d) : ∃ g : R, a g y ≠ y := by
    obtain ⟨s, hs⟩ := hfree (e.symm y).val (e.symm y).property
    refine ⟨u.symm s, fun h => hs ?_⟩
    have hh : b (u.symm s) (e.symm y) = e.symm y := e.injective (h.trans (e.apply_symm_apply y).symm)
    have hz := congrArg Subtype.val hh
    change ρ (u (u.symm s) : G) (e.symm y).val = (e.symm y).val at hz
    rwa [u.apply_symm_apply] at hz
  have hnat (g : R) : j (u g : G) = optionPermAction a g := by
    apply Equiv.ext
    intro z
    apply c.injective
    change c (c.symm ((ρ (u g : G)) (c z))) = c ((optionPermAction a g) z)
    rw [c.apply_symm_apply]
    cases z with
    | none => exact hfix (u g)
    | some y =>
      change ρ (u g : G) (e.symm y).val = (e.symm (e (b g (e.symm y)))).val
      rw [e.symm_apply_apply]
      rfl
  have hmap : P.map j = (optionPermAction a).range := by
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨u.symm ⟨g, hg⟩, ?_⟩
      rw [← hnat, u.apply_symm_apply]
    · rintro ⟨g, rfl⟩
      exact ⟨u g, (u g).property, hnat g⟩
  have hjoin := congrArg (fun H : Subgroup G => H.map j) hgen
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, hmap, ← MonoidHom.range_eq_map] at hjoin
  refine ⟨⟨a,ha⟩, j v, (orderOf_injective j hj v).trans hv, ?_,
    ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hjoin.symm)⟩⟩
  intro y
  obtain ⟨g, hg⟩ := htrans (c y)
  refine ⟨⟨j g, show j g ∈ (optionPermAction a).range ⊔ zpowers (j v) from hjoin.symm ▸ (show j g ∈ j.range from ⟨_,rfl⟩)⟩, ?_⟩
  apply c.injective
  change c (c.symm (ρ g x)) = c y
  rw [c.apply_symm_apply, hg]

end Erdos1160
