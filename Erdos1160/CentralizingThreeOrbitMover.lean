module

public import Erdos1160.MarkedOrbitMoverCount
public import Erdos1160.PrimeCycleCentralizerBudget
import all Erdos1160.Order7800SimpleCount

/-! # A marked orbit model with a mover centralizing a three-element -/

@[expose] public section

open Equiv Subgroup MulAction Finset

namespace Erdos1160

abbrev CentralizingThreePartner {X : Type} (s : Perm X) :=
  {t : Perm X // t ∈ centralizer ({s} : Set (Perm X)) ∧ orderOf s = 3 ∧
    Nat.card (Function.fixedPoints s) ≤ 8 ∧ Nat.card X ≤ 56}

theorem card_centralizingThreePartner_le {X : Type} [Finite X] (s : Perm X) :
    Nat.card (CentralizingThreePartner s) ≤ 36314510353646404239360000 := by
  classical
  by_cases h : Nonempty (CentralizingThreePartner s)
  · let j (t : CentralizingThreePartner s) : centralizer ({s} : Set (Perm X)) := ⟨t.val,t.property.1⟩
    exact (Nat.card_le_card_of_injective j (fun _ _ he => Subtype.ext (congrArg (fun z : centralizer ({s} : Set (Perm X)) => z.val) he))).trans
      (order_three_centralizer_degree_fifty_six_le s h.some.property.2.1 h.some.property.2.2.2 h.some.property.2.2.1)
  · let : IsEmpty (CentralizingThreePartner s) := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty]
    decide

theorem exists_centralizingThreePartner {G A X ι : Type} [Group G] [Group A] [Finite G] [Finite A]
    {H : Subgroup G} (m : A ≃* H) (f : G →* Perm X) (hf : Function.Injective f)
    (u : A) (t : G) (hcomm : Commute t (m u : G)) (hgen : H ⊔ zpowers t = ⊤)
    (ho : orderOf (f (m u)) = 3) (hfix : Nat.card (Function.fixedPoints (f (m u))) ≤ 8)
    (hX : Nat.card X ≤ 56) (K : ι → Subgroup A) (l : List ι)
    (e : OrbitMoverSpace K l 0 ≃ X)
    (he : ∀ (a : A) z, e (orbitMoverAction K l 0 a z) = f (m a) (e z)) :
    ∃ v : CentralizingThreePartner (orbitMoverAction K l 0 u),
      Nonempty (G ≃* ↥((orbitMoverAction K l 0).range ⊔ zpowers v.val)) := by
  let g := e.symm.permCongrHom.toMonoidHom.comp f
  have hgi := e.symm.permCongrHom.injective.comp hf
  have hm (a : A) (z : OrbitMoverSpace K l 0) : g (m a) z = orbitMoverAction K l 0 a z :=
    e.injective ((e.apply_symm_apply _).trans (he a z).symm)
  have hmap : H.map g = (orbitMoverAction K l 0).range := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨m.symm ⟨u,hu⟩,Equiv.ext fun z => ?_⟩
      have h := hm (m.symm ⟨u,hu⟩) z
      rw [m.apply_symm_apply] at h
      exact h.symm
    · rintro ⟨a,rfl⟩
      exact ⟨m a,(m a).property,Equiv.ext (hm a)⟩
  have hr : g.range = (orbitMoverAction K l 0).range ⊔ zpowers (g t) := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hmap, MonoidHom.map_zpowers]
  have hu : g (m u) = orbitMoverAction K l 0 u := Equiv.ext (hm u)
  have ho' := (e.symm.permCongrHom.orderOf_eq (f (m u))).trans ho
  change orderOf (g (m u)) = 3 at ho'
  have hfe : Nat.card (Function.fixedPoints (orbitMoverAction K l 0 u)) =
      Nat.card (Function.fixedPoints (f (m u))) := by
    apply Nat.card_congr (e.subtypeEquiv _)
    intro x
    change orbitMoverAction K l 0 u x = x ↔ f (m u) (e x) = e x
    rw [← he, e.apply_eq_iff_eq]
  refine ⟨⟨g t,mem_centralizer_singleton_iff.mpr (hu ▸ (hcomm.map g).eq),hu ▸ ho',
    hfe.trans_le hfix,(Nat.card_congr e).trans_le hX⟩,
    ⟨(MonoidHom.ofInjective hgi).trans (MulEquiv.subgroupCongr hr)⟩⟩

theorem gWith_le_centralizing_three_orbit_models {P : FiniteGrp.{0} → Prop} {h n M : ℕ}
    (ι : FiniteGrp.{0} → Type) (K : ∀ A : FiniteGrp.{0}, ι A → Subgroup A)
    (u : ∀ A : FiniteGrp.{0}, A)
    (labels : ∀ A : FiniteGrp.{0}, Finset (List (ι A)))
    (hcount : ∀ A : FiniteGrp.{0}, Nat.card A = h → (labels A).card ≤ M)
    (hrep : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → ∃ H : Subgroup G, Nat.card H = h ∧
      ∀ (A : FiniteGrp.{0}) (_ : A ≃* H), ∃ l ∈ labels A,
      ∃ t : CentralizingThreePartner (orbitMoverAction (K A) l 0 (u A)),
      Nonempty (G ≃* ↥((orbitMoverAction (K A) l 0).range ⊔ zpowers t.val))) :
    gWith P n ≤ g h * (M * 36314510353646404239360000) := by
  classical
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = h}
  let : Finite C := (classes_finite h).to_subtype
  have hr (c : C) : ∃ A : FiniteGrp.{0}, Nat.card A = h ∧ cls A = c.val := c.property
  let A (c : C) := (hr c).choose
  let F (c : C) (l : labels (A c)) := CentralizingThreePartner (orbitMoverAction (K (A c)) l.val 0 (u (A c)))
  let I := Σ c : C, Σ l : labels (A c), F c l
  let model (v : I) := cls (FiniteGrp.of ↥((orbitMoverAction (K (A v.1)) v.2.1.val 0).range ⊔ zpowers v.2.2.val))
  have hcov : classesWith P n ⊆ Set.range model := by
    rintro _ ⟨G,⟨hG,hP⟩,rfl⟩
    obtain ⟨H,hH,hm⟩ := hrep G hG hP
    let c : C := ⟨cls (FiniteGrp.of H),FiniteGrp.of H,hH,rfl⟩
    obtain ⟨m⟩ := (cls_eq_iff _ _).mp (hr c).choose_spec.2
    obtain ⟨l,hl,t,he⟩ := hm (A c) m
    exact ⟨⟨c,⟨l,hl⟩,t⟩,((cls_eq_iff G _).mpr he).symm⟩
  have hcard (c : C) : Nat.card (Σ l : labels (A c), F c l) ≤ M * 36314510353646404239360000 := by
    apply (SeedThirteen.Order7800.sigma_le _ (fun l => card_centralizingThreePartner_le _)).trans
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ (hcount _ (hr c).choose_spec.1)
  exact ((Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)).trans
      (SeedThirteen.Order7800.sigma_le _ hcard)

end Erdos1160
