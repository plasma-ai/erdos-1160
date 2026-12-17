module

public import Erdos1160.OrbitProfileModels
public import Erdos1160.PrimeOrderPermutationInventory
public import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order7800SimpleCount

@[expose] public section

open Equiv Subgroup MulAction Finset

namespace Erdos1160

abbrev OrbitMoverSpace {A ι : Type} [Group A] (K : ι → Subgroup A) (l : List ι) (fixed : ℕ) :=
  Fin fixed ⊕ OrbitProfileSpace K l

noncomputable def orbitMoverAction {A ι : Type} [Group A] (K : ι → Subgroup A) (l : List ι) (fixed : ℕ) :
    A →* Perm (OrbitMoverSpace K l fixed) where
  toFun a := Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight (fun _ => MulAction.toPerm a))
  map_one' := by ext (i | ⟨i,q⟩) <;> simp
  map_mul' a b := by ext (i | ⟨i,q⟩) <;> simp [mul_smul]

abbrev OrbitMoverPartner (X : Type) (d : ℕ) := {t : Perm X // orderOf t = 2 ∧ Nat.card X = d}

/-- A normalized stabilizer action and an outside involution recover the ambient group. -/
theorem exists_orbitMoverPartner {G A X ι : Type} [Group G] [Group A] [Finite G] [Finite A]
    {H : Subgroup G} (m : A ≃* H) (f : G →* Perm X) (hf : Function.Injective f)
    (t : G) (ht : orderOf t = 2) (hgen : H ⊔ zpowers t = ⊤)
    (K : ι → Subgroup A) (l : List ι) (fixed d : ℕ) (hX : Nat.card X = d)
    (e : OrbitMoverSpace K l fixed ≃ X)
    (he : ∀ (a : A) z, e (orbitMoverAction K l fixed a z) = f (m a) (e z)) :
    ∃ v : OrbitMoverPartner (OrbitMoverSpace K l fixed) d,
      Nonempty (G ≃* ↥((orbitMoverAction K l fixed).range ⊔ zpowers v.val)) := by
  let g := e.symm.permCongrHom.toMonoidHom.comp f
  have hgi := e.symm.permCongrHom.injective.comp hf
  have hm (a : A) (z : OrbitMoverSpace K l fixed) : g (m a) z = orbitMoverAction K l fixed a z :=
    e.injective ((e.apply_symm_apply _).trans (he a z).symm)
  have hmap : H.map g = (orbitMoverAction K l fixed).range := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨m.symm ⟨u,hu⟩,Equiv.ext fun z => ?_⟩
      have h := hm (m.symm ⟨u,hu⟩) z
      rw [m.apply_symm_apply] at h
      exact h.symm
    · rintro ⟨a,rfl⟩
      exact ⟨m a,(m a).property,Equiv.ext (hm a)⟩
  have hr : g.range = (orbitMoverAction K l fixed).range ⊔ zpowers (g t) := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hmap, MonoidHom.map_zpowers]
  exact ⟨⟨g t, (orderOf_injective g hgi t).trans ht, (Nat.card_congr e).trans hX⟩,
    ⟨(MonoidHom.ofInjective hgi).trans (MulEquiv.subgroupCongr hr)⟩⟩

theorem card_orbitMoverPartner_le (X : Type) [Finite X] (d : ℕ) :
    Nat.card (OrbitMoverPartner X d) ≤ Nat.card {t : Perm (Fin d) // orderOf t = 2} := by
  classical
  by_cases h : Nonempty (OrbitMoverPartner X d)
  · let e := (Finite.equivFin X).trans (finCongr h.some.property.2)
    let j (t : OrbitMoverPartner X d) : {x : Perm (Fin d) // orderOf x = 2} :=
      ⟨e.permCongr t.val,(e.permCongrHom.orderOf_eq t.val).trans t.property.1⟩
    exact Nat.card_le_card_of_injective j fun _ _ he =>
      Subtype.ext (e.permCongr.injective (congrArg Subtype.val he))
  · let : IsEmpty (OrbitMoverPartner X d) := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- Price the stabilizer class, its orbit profile and the outside mover. -/
theorem gWith_le_marked_orbit_models {P : FiniteGrp.{0} → Prop} {h n d M fixed : ℕ}
    (ι : FiniteGrp.{0} → Type) (K : ∀ A : FiniteGrp.{0}, ι A → Subgroup A)
    (labels : ∀ A : FiniteGrp.{0}, Finset (List (ι A)))
    (hcount : ∀ A : FiniteGrp.{0}, Nat.card A = h → (labels A).card ≤ M)
    (hrep : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → ∃ H : Subgroup G, Nat.card H = h ∧
      ∀ (A : FiniteGrp.{0}) (_ : A ≃* H), ∃ l ∈ labels A,
      ∃ t : OrbitMoverPartner (OrbitMoverSpace (K A) l fixed) d,
      Nonempty (G ≃* ↥((orbitMoverAction (K A) l fixed).range ⊔ zpowers t.val))) :
    gWith P n ≤ g h * (M * Nat.card {t : Perm (Fin d) // orderOf t = 2}) := by
  classical
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = h}
  let : Finite C := (classes_finite h).to_subtype
  have hr (c : C) : ∃ A : FiniteGrp.{0}, Nat.card A = h ∧ cls A = c.val := c.property
  let A (c : C) := (hr c).choose
  let F (c : C) (l : labels (A c)) := OrbitMoverPartner (OrbitMoverSpace (K (A c)) l.val fixed) d
  let I := Σ c : C, Σ l : labels (A c), F c l
  let model (v : I) := cls (FiniteGrp.of ↥((orbitMoverAction (K (A v.1)) v.2.1.val fixed).range ⊔ zpowers v.2.2.val))
  have hcov : classesWith P n ⊆ Set.range model := by
    rintro _ ⟨G,⟨hG,hP⟩,rfl⟩
    obtain ⟨H,hH,hm⟩ := hrep G hG hP
    let c : C := ⟨cls (FiniteGrp.of H),FiniteGrp.of H,hH,rfl⟩
    obtain ⟨m⟩ := (cls_eq_iff _ _).mp (hr c).choose_spec.2
    obtain ⟨l,hl,t,he⟩ := hm (A c) m
    exact ⟨⟨c,⟨l,hl⟩,t⟩,((cls_eq_iff G _).mpr he).symm⟩
  have hcard (c : C) : Nat.card (Σ l : labels (A c), F c l) ≤ M * Nat.card {t : Perm (Fin d) // orderOf t = 2} := by
    apply (SeedThirteen.Order7800.sigma_le _ (fun l => card_orbitMoverPartner_le _ d)).trans
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ (hcount _ (hr c).choose_spec.1)
  exact ((Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)).trans
      (SeedThirteen.Order7800.sigma_le _ hcard)

end Erdos1160
