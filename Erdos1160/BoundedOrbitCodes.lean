module

public import Erdos1160.BoundedOrbitAction
import all Erdos1160.BoundedOrbitAction
import all Erdos1160.FixedPointFreeActionOrbit

/-! # Pointed orbit codes for labelled actions with bounded orbit count -/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160.Order25920

private abbrev BoundedOrbitCode {P X : Type} [Group P] (x : X) (k : ℕ) :=
  Σ H : {H : Subgroup P // H.index ≤ Nat.card X},
    Σ f : PointedCosetEmbedding H.val x, BoundedAction P ((Set.range f.val)ᶜ : Set X) k

private noncomputable def readBoundedOrbitCode {P X : Type} [Group P] {x : X} {k : ℕ}
    (c : BoundedOrbitCode (P := P) x k) : P →* Perm X :=
  (orbitSumEquiv c.2.1.val).permCongrHom.toMonoidHom.comp
    ((Perm.sumCongrHom _ _).comp ((toPermHom P (P ⧸ c.1.val)).prod c.2.2.val))

/-- Recording one orbit reduces the number of required orbit representatives by one. -/
theorem card_boundedAction_le_orbit_codes {P X : Type} [Group P] [Finite P] [Finite X] (x : X) (k : ℕ) :
    Nat.card (BoundedAction P X (k+1)) ≤
      Nat.card (Σ H : {H : Subgroup P // H.index ≤ Nat.card X},
        Σ f : PointedCosetEmbedding H.val x, BoundedAction P ((Set.range f.val)ᶜ : Set X) k) := by
  classical
  let D := BoundedOrbitCode (P := P) x k
  have hcover (a : BoundedAction P X (k+1)) : ∃ c : D, readBoundedOrbitCode c = a.val := by
    let : MulAction P X := MulAction.compHom X a.val
    let H := stabilizer P x
    let f : (P ⧸ H) ↪ X := ⟨ofQuotientStabilizer P x, injective_ofQuotientStabilizer P x⟩
    have h₂ : H.index ≤ Nat.card X := (index_eq_card H) ▸ Nat.card_le_card_of_injective f f.injective
    have hf : f (QuotientGroup.mk 1) = x := one_smul P x
    let Y := (Set.range f)ᶜ
    have hmove (g : P) (y : X) (hy : y ∈ Y) : a.val g y ∈ Y := by
      rintro ⟨q, hq⟩
      apply hy
      refine ⟨g⁻¹ • q, ?_⟩
      change ofQuotientStabilizer P x (g⁻¹ • q) = y
      rw [ofQuotientStabilizer_smul]
      change (g⁻¹ : P) • f q = y
      rw [hq]
      exact inv_smul_smul g y
    let b : P →* Perm Y :=
      { toFun g := (a.val g).subtypePermOfFintype (hmove g)
        map_one' := by ext y; exact Equiv.congr_fun a.val.map_one _
        map_mul' g h := by ext y; exact Equiv.congr_fun (a.val.map_mul g h) _ }
    have closed (g : P) {y : X} (hy : y ∈ Set.range f) : a.val g y ∈ Set.range f := by
      obtain ⟨q,rfl⟩ := hy
      exact ⟨g • q,ofQuotientStabilizer_smul P x g q⟩
    have cover := cover_complement a.property x (show x ∈ Set.range f from ⟨_,hf⟩) closed b
      (fun _ _ => rfl)
    let c : D := ⟨⟨H,h₂⟩, ⟨f,hf⟩, b, cover⟩
    refine ⟨c, ?_⟩
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro y
    obtain ⟨z,rfl⟩ := (orbitSumEquiv f).surjective y
    change orbitSumEquiv f ((Equiv.sumCongr (toPermHom P (P ⧸ H) g) (b g)) ((orbitSumEquiv f).symm ((orbitSumEquiv f) z))) = _
    rw [(orbitSumEquiv f).symm_apply_apply]
    cases z with
    | inl q => exact ofQuotientStabilizer_smul P x g q
    | inr y => rfl
  let pick (a : BoundedAction P X (k+1)) : D := (hcover a).choose
  have hi : Function.Injective pick := fun a b e => Subtype.ext
    ((hcover a).choose_spec.symm.trans ((congrArg readBoundedOrbitCode e).trans (hcover b).choose_spec))
  let : Finite (Subgroup P) := Finite.of_injective (fun H : Subgroup P => (H : Set P)) SetLike.coe_injective
  exact Nat.card_le_card_of_injective pick hi

end Erdos1160.Order25920
