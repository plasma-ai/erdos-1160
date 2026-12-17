module

public import Erdos1160.MarkedOrbitMoverCount
import all Erdos1160.Order7800SimpleCount

/-! # Counting marked orbit models with one presentation per stabilizer isomorphism class -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

theorem gWith_le_presented_orbit_models {P : FiniteGrp.{0} → Prop} {h n d M fixed : ℕ}
    {I : Type} (actor : I → FiniteGrp.{0}) (order : ∀ i, Nat.card (actor i) = h)
    (ι : I → Type) (K : ∀ i, ι i → Subgroup (actor i)) (labels : ∀ i, Finset (List (ι i)))
    (hcount : ∀ i, (labels i).card ≤ M)
    (hrep : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → ∃ H : Subgroup G,
      (∃ i, Nonempty (actor i ≃* H)) ∧
      ∀ (i : I) (_ : actor i ≃* H), ∃ l ∈ labels i,
        ∃ t : OrbitMoverPartner (OrbitMoverSpace (K i) l fixed) d,
          Nonempty (G ≃* ↥((orbitMoverAction (K i) l fixed).range ⊔ zpowers t.val))) :
    gWith P n ≤ g h * (M * Nat.card {t : Perm (Fin d) // orderOf t = 2}) := by
  classical
  let C := Set.range (fun i : I => cls (actor i))
  have hsub : C ⊆ cls '' {A : FiniteGrp.{0} | Nat.card A = h} := by
    rintro _ ⟨i,rfl⟩
    exact ⟨actor i,order i,rfl⟩
  let : Finite C := ((classes_finite h).subset hsub).to_subtype
  have hc : Nat.card C ≤ g h := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub (classes_finite h)
  let rep (c : C) : I := c.property.choose
  have hclass (c : C) : cls (actor (rep c)) = c.val := c.property.choose_spec
  let V (c : C) (l : labels (rep c)) := OrbitMoverPartner (OrbitMoverSpace (K (rep c)) l.val fixed) d
  let Z := Σ c : C, Σ l : labels (rep c), V c l
  let model (z : Z) := cls (FiniteGrp.of ↥((orbitMoverAction (K (rep z.1)) z.2.1.val fixed).range ⊔ zpowers z.2.2.val))
  have hcov : classesWith P n ⊆ Set.range model := by
    rintro _ ⟨G,⟨hG,hP⟩,rfl⟩
    obtain ⟨H,⟨j,⟨a⟩⟩,hm⟩ := hrep G hG hP
    let c : C := ⟨cls (FiniteGrp.of H),j,(cls_eq_iff _ _).mpr ⟨a⟩⟩
    obtain ⟨b⟩ := (cls_eq_iff (actor (rep c)) (FiniteGrp.of H)).mp (hclass c)
    obtain ⟨l,hl,v,he⟩ := hm _ b
    exact ⟨⟨c,⟨l,hl⟩,v⟩,((cls_eq_iff G _).mpr he).symm⟩
  have hcost (c : C) : Nat.card (Σ l : labels (rep c), V c l) ≤ M * Nat.card {t : Perm (Fin d) // orderOf t = 2} := by
    apply (SeedThirteen.Order7800.sigma_le _ (fun l => card_orbitMoverPartner_le _ d)).trans
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ (hcount _)
  exact ((Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)).trans
    ((SeedThirteen.Order7800.sigma_le _ hcost).trans (Nat.mul_le_mul_right _ hc))

end Erdos1160
