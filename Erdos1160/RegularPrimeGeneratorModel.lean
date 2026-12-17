module

public import Erdos1160.PrimePowerOneGeneratorCount
public import Mathlib.Data.Finite.Perm

@[expose] public section

open Equiv

namespace Erdos1160

private def regularHom {d : ℕ} {R : Type} [Group R] (e : R ≃ Fin d) : R →* Perm (Fin d) where
  toFun x := e.permCongr (Equiv.mulLeft x)
  map_one' := by
    apply Equiv.ext
    intro i
    change e (1 * e.symm i) = i
    rw [one_mul, e.apply_symm_apply]
  map_mul' x y := by
    apply Equiv.ext
    intro i
    change e ((x * y) * e.symm i) = e (x * e.symm (e (y * e.symm i)))
    rw [e.symm_apply_apply, mul_assoc]

private theorem map_regular_subgroup {d : ℕ} [NeZero d] {R : Type} [Group R] (H : Subgroup (Perm (Fin d)))
    (a : H ≃ Fin d) (ha : ∀ x : H, a x = x.val 0) (u : H ≃* R) (e : R ≃ Fin d) :
    H.map ((a.symm.trans (u.toEquiv.trans e)).permCongrHom.toMonoidHom) =
      (regularHom e).range := by
  let b := a.symm.trans (u.toEquiv.trans e)
  have hb (x : H) : b (a x) = e (u x) := by
    change e (u (a.symm (a x))) = e (u x)
    rw [a.symm_apply_apply]
  have hconj (x : H) : b.permCongr x.val = regularHom e (u x) := by
    apply Equiv.ext
    intro i
    obtain ⟨y, rfl⟩ := (a.trans b).surjective i
    change b (x.val (b.symm (b (a y)))) = e (u x * e.symm (b (a y)))
    rw [b.symm_apply_apply, hb y, e.symm_apply_apply, ha y]
    change b ((x * y : H).val 0) = e (u x * u y)
    rw [← ha (x * y), hb, map_mul]
  change H.map b.permCongrHom.toMonoidHom = (regularHom e).range
  ext t
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨u ⟨t, ht⟩, (hconj ⟨t, ht⟩).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := u.surjective x
    exact ⟨y.val, y.property, hconj y⟩

def HasRegularPrimeGeneratorModel (d q : ℕ) [NeZero d] (G : FiniteGrp.{0}) : Prop :=
  ∃ H : Subgroup (Perm (Fin d)), Nat.card H = d ∧ Function.Bijective (fun h : H => h.val 0) ∧
    ∃ t : Perm (Fin d), orderOf t = q ∧ Nonempty (G ≃* ↥(H ⊔ Subgroup.zpowers t))

theorem gWith_regular_prime_generator_model_le (d q n : ℕ) [NeZero d] :
    gWith (HasRegularPrimeGeneratorModel d q) n ≤ g d * Nat.card {t : Perm (Fin d) // orderOf t = q} := by
  classical
  let X := {t : Perm (Fin d) // orderOf t = q}
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = d}
  let : Finite C := (classes_finite d).to_subtype
  have hrep (c : C) : ∃ R : FiniteGrp.{0}, Nat.card R = d ∧ cls R = c.val := by
    obtain ⟨R, hR, he⟩ := c.property
    exact ⟨R, hR, he⟩
  let R (c : C) := (hrep c).choose
  let e (c : C) : R c ≃ Fin d :=
    (Finite.equivFin (R c)).trans (finCongr (hrep c).choose_spec.1)
  let code (ct : C × X) :=
    cls (FiniteGrp.of ↥((regularHom (e ct.1)).range ⊔ Subgroup.zpowers ct.2.val))
  have hcover : classesWith (HasRegularPrimeGeneratorModel d q) n ⊆ Set.range code := by
    rintro _ ⟨G, ⟨_, hG⟩, rfl⟩
    obtain ⟨H, hH, hact, t, ht, ⟨h⟩⟩ := hG
    let c : C := ⟨cls (FiniteGrp.of H), FiniteGrp.of H, hH, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff _ _).mp (hrep c).choose_spec.2.symm
    change H ≃* R c at u
    let a : H ≃ Fin d := Equiv.ofBijective _ hact
    let b := a.symm.trans (u.toEquiv.trans (e c))
    have hreg := map_regular_subgroup H a (fun _ => rfl) u (e c)
    let t' : X := ⟨b.permCongrHom t, (orderOf_injective b.permCongrHom.toMonoidHom b.permCongrHom.injective t).trans ht⟩
    have hmap : (H ⊔ Subgroup.zpowers t).map b.permCongrHom.toMonoidHom =
        (regularHom (e c)).range ⊔ Subgroup.zpowers t'.val := by
      rw [Subgroup.map_sup, MonoidHom.map_zpowers, hreg]
      rfl
    let hmodel := h.trans (((H ⊔ Subgroup.zpowers t).equivMapOfInjective
      b.permCongrHom.toMonoidHom b.permCongrHom.injective).trans (MulEquiv.subgroupCongr hmap))
    exact ⟨⟨c, t'⟩, ((cls_eq_iff G _).mpr ⟨hmodel⟩).symm⟩
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (C × X) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = Nat.card C * Nat.card X := Nat.card_prod _ _
    _ = _ := by rw [show Nat.card C = g d from Nat.card_coe_set_eq _]

end Erdos1160
