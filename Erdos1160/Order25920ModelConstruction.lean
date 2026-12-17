module

public import Erdos1160.Order25920ModelPrices
import all Erdos1160.BoundedOrbitAction

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order25920

variable {G : FiniteGrp.{0}} {R X : Type} [Group R] [Finite X]

private theorem range_actor (P : Subgroup G) (u : R ≃* P) {Y : Type} (j : G →* Perm Y) :
    P.map j = (j.comp (P.subtype.comp u.toMonoidHom)).range := by
  ext h
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨u.symm ⟨g,hg⟩, by simp⟩
  · rintro ⟨g,rfl⟩
    exact ⟨u g,(u g).property,rfl⟩

theorem small_model_of_action (P : Subgroup G) (u : R ≃* P)
    (j : G →* Perm (Fin 16)) (hj : Function.Injective j) (x y : G)
    (hx : orderOf x = 5) (hy : orderOf y = 5) (gen : (P ⊔ zpowers x) ⊔ zpowers y = ⊤) :
    SmallModel R G := by
  let a := j.comp (P.subtype.comp u.toMonoidHom)
  have ha : OrbitCover a 16 := by simpa only [Nat.card_fin] using orbitCover_of_card a
  have join := congrArg (fun H : Subgroup G => H.map j) gen
  rw [Subgroup.map_sup,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,
    range_actor P u j,← MonoidHom.range_eq_map] at join
  exact ⟨⟨a,ha⟩,j x,j y,⟨(orderOf_injective j hj x).trans hx,by simp⟩,
    ⟨(orderOf_injective j hj y).trans hy,by simp⟩,
    ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr join.symm)⟩⟩

theorem ordinary_model_of_action (P : Subgroup G) (u : R ≃* P) {d : ℕ}
    (ρ : G →* Perm X) (hρ : Function.Injective ρ)
    (trans : ∀ x y : X, ∃ g : G, ρ g x = y) (card : Nat.card X = d+1)
    (v : G) (hv : orderOf v = 5) (gen : P ⊔ zpowers v = ⊤) :
    OrdinaryModel R d G := by
  let Y := Option (Fin d)
  have hY : Nat.card Y = d+1 := by rw [Finite.card_option,Nat.card_fin]
  let c : Y ≃ X := (Finite.equivFin Y).trans ((finCongr (hY.trans card.symm)).trans (Finite.equivFin X).symm)
  let j := c.symm.permCongrHom.toMonoidHom.comp ρ
  have hj : Function.Injective j := c.symm.permCongrHom.injective.comp hρ
  let a := j.comp (P.subtype.comp u.toMonoidHom)
  have ha : OrbitCover a (d+1) := hY ▸ orbitCover_of_card a
  have join := congrArg (fun H : Subgroup G => H.map j) gen
  rw [Subgroup.map_sup,MonoidHom.map_zpowers,range_actor P u j,← MonoidHom.range_eq_map] at join
  refine ⟨⟨a,ha⟩, j v,⟨(orderOf_injective j hj v).trans hv,by simp⟩,?_,
    ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr join.symm)⟩⟩
  intro y
  obtain ⟨g,hg⟩ := trans (c none) (c y)
  refine ⟨⟨j g,join.symm ▸ (show j g ∈ j.range from ⟨_,rfl⟩)⟩,?_⟩
  exact c.symm_apply_eq.mpr hg

private theorem orbitCover_change {Y : Type} {a : R →* Perm X} {k : ℕ}
    (e : X ≃ Y) (cover : OrbitCover a k) :
    OrbitCover (e.permCongrHom.toMonoidHom.comp a) k := by
  obtain ⟨s,hs,hit⟩ := cover
  refine ⟨e '' s,(Set.ncard_image_le s.toFinite).trans hs,?_⟩
  intro y
  obtain ⟨z,hz,g,hg⟩ := hit (e.symm y)
  refine ⟨e z,⟨z,hz,rfl⟩,g,?_⟩
  change e (a g (e.symm (e z))) = y
  rw [e.symm_apply_apply,hg,e.apply_symm_apply]

theorem marked_model_of_action (P : Subgroup G) (u : R ≃* P) (x : X)
    (ρ : G →* Perm X) (hρ : Function.Injective ρ)
    (htrans : ∀ y, ∃ g, ρ g x = y) (hfix : ∀ g : P, ρ g x = x)
    {k : ℕ} (cover : OrbitCover (ρ.comp P.subtype) (k+1)) (hX : Nat.card X = 40)
    (v : G) (hv : orderOf v = 5) (free : ∀ y, ρ v y ≠ y) (hgen : P ⊔ zpowers v = ⊤) :
    MarkedModel R k G := by
  classical
  let Y := {y : X // y ≠ x}
  have hY : Nat.card Y = 39 := by
    have h := Nat.card_congr (Equiv.optionSubtypeNe x)
    change Nat.card (Option Y) = Nat.card X at h
    rw [Finite.card_option,hX] at h
    omega
  let e := (Finite.equivFin Y).trans (finCongr hY)
  let c : Option (Fin 39) ≃ X := e.symm.optionCongr.trans (Equiv.optionSubtypeNe x)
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
  have coverR : OrbitCover (ρ.comp (P.subtype.comp u.toMonoidHom)) (k+1) := by
    obtain ⟨s,hs,hit⟩ := cover
    refine ⟨s,hs,?_⟩
    intro y
    obtain ⟨w,hw,g,hg⟩ := hit y
    refine ⟨w,hw,u.symm g,?_⟩
    simpa using hg
  have hYcover : OrbitCover b k := by
    apply cover_complement coverR (U := {x}) x rfl _ b (fun _ _ => rfl)
    rintro g y rfl
    exact hfix (u g)
  have ha : OrbitCover a k := orbitCover_change e hYcover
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
  refine ⟨⟨a,ha⟩, j v, ⟨(orderOf_injective j hj v).trans hv,?_⟩, ?_,
    ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hjoin.symm)⟩⟩
  · intro _ y hy
    exact free (c y) (c.symm_apply_eq.mp hy)
  intro y
  obtain ⟨g, hg⟩ := htrans (c y)
  refine ⟨⟨j g, show j g ∈ (optionPermAction a).range ⊔ zpowers (j v) from hjoin.symm ▸ (show j g ∈ j.range from ⟨_,rfl⟩)⟩, ?_⟩
  apply c.injective
  change c (c.symm (ρ g x)) = c y
  rw [c.apply_symm_apply, hg]

end Erdos1160.Order25920
