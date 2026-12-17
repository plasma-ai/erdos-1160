module

public import Erdos1160.Order7800FiveOrbitModels
import Erdos1160.PrimeSquareAndFifteen

public section

open Equiv Finset Subgroup MulAction
namespace Erdos1160.SeedThirteen
namespace Order7800

variable {A : Type} [Group A]

abbrev Partner (d : Profile A) :=
  {H : Subgroup (Perm (Space d)) // Nat.card H = 13 ∧ Nat.card (Space d) = 26}

private theorem exists_model (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7800)
    [Finite A] (P : Sylow 5 G) (m : A ≃* P) :
    ∃ (d : Profile A) (t : Partner d), Nonempty (G ≃* ↥((toPermHom A (Space d)).range ⊔ t.val)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let T : Sylow 13 G := default
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 312) hG (by decide)).1
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 600) hG (by decide)).1
  obtain ⟨f,hf⟩ := exists_faithful_action_of_simple_order7800 G hG
  let : MulAction A (Fin 26) := MulAction.compHom _ (f.comp (P.toSubgroup.subtype.comp m.toMonoidHom))
  have hA : Nat.card A = 25 := (Nat.card_congr m.toEquiv).trans hP
  obtain ⟨d,e,he⟩ := equivariant_profile (X := Fin 26) hA (Nat.card_fin 26)
  let g := e.symm.permCongrHom.toMonoidHom.comp f
  have hgi : Function.Injective g := e.symm.permCongrHom.injective.comp hf
  have hm (a : A) (x : Space d) : g (m a : G) x = a • x := e.injective
    ((e.apply_symm_apply _).trans (he a x).symm)
  have hmap : P.toSubgroup.map g = (toPermHom A (Space d)).range := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨m.symm ⟨u,hu⟩, Equiv.ext fun x => ?_⟩
      have h := hm (m.symm ⟨u,hu⟩) x
      rw [m.apply_symm_apply] at h
      exact h.symm
    · rintro ⟨a,rfl⟩
      exact ⟨m a,(m a).property,Equiv.ext (hm a)⟩
  have hr : g.range = (toPermHom A (Space d)).range ⊔ T.toSubgroup.map g := by
    rw [← Subgroup.map_top, ← order7800_sylow_sup hG P T, Subgroup.map_sup, hmap]
  exact ⟨d, ⟨T.toSubgroup.map g, (card_map_of_injective hgi).trans hT,
    (Nat.card_congr e).trans (Nat.card_fin 26)⟩, ⟨(MonoidHom.ofInjective hgi).trans (MulEquiv.subgroupCongr hr)⟩⟩

private theorem card_partner [Finite A] (d : Profile A) :
    Nat.card (Partner d) ≤ 99430834026254734080000 := by
  classical
  let : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  let : Finite (Subgroup (Perm (Fin 26))) := Finite.of_injective
    (fun H : Subgroup (Perm (Fin 26)) => (H : Set (Perm (Fin 26)))) SetLike.coe_injective
  by_cases hn : Nonempty (Partner d)
  swap
  · let : IsEmpty (Partner d) := not_nonempty_iff.mp hn
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  let e := (Finite.equivFin (Space d)).trans (finCongr hn.some.property.2)
  let k := e.permCongrHom
  let f (t : Partner d) : {H : Subgroup (Perm (Fin 26)) // Nat.card H = 13} :=
    ⟨t.val.map k.toMonoidHom,(card_map_of_injective k.injective).trans t.property.1⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    ((Subgroup.map_injective k.injective) (congrArg Subtype.val h))
  exact ((Nat.card_le_card_of_injective f hi).trans card_order_thirteen_subgroups_perm_twenty_six_le).trans_eq
    (by decide +kernel)

private theorem sigma_le {I : Type*} [Finite I] (F : I → Type*) [∀ i, Finite (F i)]
    {b : ℕ} (h : ∀ i, Nat.card (F i) ≤ b) : Nat.card (Sigma F) ≤ Nat.card I * b := by
  let := Fintype.ofFinite I
  rw [Nat.card_sigma,Nat.card_eq_fintype_card]
  calc
    ∑ i, Nat.card (F i) ≤ ∑ _i : I, b := Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card I * b := by simp

end Order7800

open Order7800
theorem gWith_order7800_simple_le : gWith (fun G => IsSimpleGroup G) 7800 ≤ 92072952308311883758080000 := by
  classical
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = 25}
  let : Finite C := (classes_finite 25).to_subtype
  have hrep (c : C) : ∃ R : FiniteGrp.{0}, Nat.card R = 25 ∧ cls R = c.val := c.property
  let A (c : C) := (hrep c).choose
  let (c : C) : Finite (Subgroup (A c)) := Finite.of_injective
    (fun H : Subgroup (A c) => (H : Set (A c))) SetLike.coe_injective
  let (c : C) (d : Profile (A c)) : Finite (Subgroup (Perm (Space d))) := Finite.of_injective
    (fun H : Subgroup (Perm (Space d)) => (H : Set (Perm (Space d)))) SetLike.coe_injective
  let I := Σ c : C, Σ d : Profile (A c), Partner d
  let model (i : I) := FiniteGrp.of ↥((toPermHom (A i.1) (Space i.2.1)).range ⊔ i.2.2.val)
  have hsub : classesWith (fun G => IsSimpleGroup G) 7800 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG,hs⟩,rfl⟩
    let : IsSimpleGroup G := hs
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P : Sylow 5 G := default
    have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 312) hG (by decide)).1
    let c : C := ⟨cls (FiniteGrp.of P),FiniteGrp.of P,hP,rfl⟩
    obtain ⟨m⟩ := (cls_eq_iff _ _).mp (hrep c).choose_spec.2
    change A c ≃* P at m
    obtain ⟨d,t,he⟩ := Order7800.exists_model G hG P m
    exact ⟨⟨c,d,t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  have hcard (c : C) : Nat.card (Σ d : Profile (A c), Partner d) ≤ 463 * 99430834026254734080000 :=
    (Order7800.sigma_le _ fun d => Order7800.card_partner d).trans
      (Nat.mul_le_mul_right _ (card_profile_le (A := A c) (hrep c).choose_spec.1))
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ Nat.card C * (463 * 99430834026254734080000) := Order7800.sigma_le _ hcard
    _ = _ := by rw [show Nat.card C = 2 from g_prime_sq Nat.prime_five]

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.gWith_order7800_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.gWith_order7800_simple_le
