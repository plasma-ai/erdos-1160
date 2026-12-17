module

public import Erdos1160.Order2268CosetTemplate
public import Erdos1160.Order2268OrbitMatching

/-!
# Involutions on the ordered Sylow coset models
-/

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160.Order2268CosetData

variable {A : Type*} [Group A]

/-- An involution exchanges the base point with a chosen orbit representative and
takes each orbit of the two-point stabilizer to another of its orbits. -/
structure Matches (d : Order2268CosetData A) (i : Fin d.rows) (t : FreeMatching d.Space) : Prop where
  card_space : Nat.card d.Space = 28
  swap : t.val none = d.rep i
  moved : ∃ x : d.Space, Nat.card (orbit (stabilizer A (d.rep i)) x) = 3 ∨
    Nat.card (orbit (stabilizer A (d.rep i)) x) = 9
  orbit_iff : ∀ x y : d.Space, y ∈ orbit (stabilizer A (d.rep i)) x ↔
    t.val y ∈ orbit (stabilizer A (d.rep i)) (t.val x)

private theorem exists_to_rep (d : Order2268CosetData A) (x : d.Space) (hx : x ≠ none) :
    ∃ (i : Fin d.rows) (a : A), a • x = d.rep i := by
  cases x with
  | none => exact (hx rfl).elim
  | some v =>
    obtain ⟨i, q⟩ := v
    induction q using Quotient.inductionOn' with
    | _ g =>
      refine ⟨i, g⁻¹, ?_⟩
      change some ⟨i, QuotientGroup.mk (g⁻¹ * g)⟩ = d.rep i
      rw [inv_mul_cancel]
      rfl

private theorem moved_orbit {X : Type*} [Finite X] {K : Type*} [Group K] [Finite K]
    [MulAction K X] (hc : Nat.card K = 3 ∨ Nat.card K = 9)
    (faithful : Function.Injective (toPermHom K X)) :
    ∃ x : X, Nat.card (orbit K x) = 3 ∨ Nat.card (orbit K x) = 9 := by
  classical
  have hd : Nat.card K ∣ 9 := hc.elim (fun h => h ▸ (by decide : 3 ∣ 9)) (fun h => h ▸ dvd_refl _)
  have hnt : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  have hperm : toPermHom K X k ≠ 1 := fun h => hk (faithful (h.trans (map_one (toPermHom K X)).symm))
  obtain ⟨x, hx⟩ : ∃ x : X, k • x ≠ x := by
    by_contra! h
    exact hperm (Equiv.ext h)
  have hsize : 1 < Nat.card (orbit K x) := by
    apply Finite.one_lt_card_iff_nontrivial.mpr
    exact ⟨⟨⟨k • x, ⟨k, rfl⟩⟩, ⟨x, mem_orbit_self x⟩,
      fun h => hx (congrArg Subtype.val h)⟩⟩
  have hprod := Nat.card_congr (orbitProdStabilizerEquivGroup K x)
  rw [Nat.card_prod] at hprod
  have hdiv : Nat.card (orbit K x) ∣ 9 := (Dvd.dvd.trans ⟨_, hprod.symm⟩ hd)
  have hall : ∀ n ∈ (9 : ℕ).divisors, 1 < n → n = 3 ∨ n = 9 := by decide +kernel
  exact ⟨x, hall _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hsize⟩

/-- Each simple group of order 2268 is generated on the ordered coset space by
the marked Sylow subgroup and one normalized fixed-point-free involution. -/
theorem exists_matching_model {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 2268) (P : Sylow 3 G) (m : A ≃* P) :
    ∃ (d : Order2268CosetData A) (i : Fin d.rows) (t : FreeMatching d.Space), d.Matches i t ∧
      Nonempty (G ≃* ↥((toPermHom A d.Space).range ⊔ zpowers t.val)) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Finite A := Finite.of_equiv P m.symm.toEquiv
  obtain ⟨d, e, hbase, he⟩ := exists_sylow_equiv hG P m
  let f := e.symm.permCongrHom.toMonoidHom.comp (toPermHom G (Sylow 3 G))
  have hf (g : G) (x : d.Space) : e (f g x) = g • e x := e.apply_symm_apply _
  have hma (a : A) (x : d.Space) : f (m a : G) x = a • x :=
    e.injective ((hf _ _).trans (he _ _).symm)
  have hmem (g : G) (x : d.Space) : f g x = x ↔ g ∈ (e x).toSubgroup := by
    rw [← e.injective.eq_iff, hf, Sylow.smul_eq_iff_mem_normalizer, order2268_three_normalizer_eq hG]
  have hnfix (g : G) (hg : orderOf g = 2) (x : d.Space) : f g x ≠ x := by
    intro hh
    have hd := (e x).toSubgroup.orderOf_dvd_natCard ((hmem g x).1 hh)
    rw [hg, order2268_sylow_three_card hG] at hd
    exact (by decide : ¬ 2 ∣ 81) hd
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  have hfi : Function.Injective f := (MonoidHom.ker_eq_bot_iff _).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right fun ht => hnfix u hu none
      (congrArg (fun z : Perm d.Space => z none) ((show u ∈ f.ker from ht ▸ mem_top _))))
  obtain ⟨i, a, ha⟩ := exists_to_rep d (f u none) (hnfix u hu none)
  let v := MulAut.conj (m a : G) u
  have hv : orderOf v = 2 := ((MulAut.conj (m a : G)).orderOf_eq u).trans hu
  have hvv : v * v = 1 := by rw [← pow_two, ← hv, pow_orderOf_eq_one]
  have hsq (x : d.Space) : f v (f v x) = x := by
    change (f v * f v) x = x
    rw [← map_mul, hvv, map_one]; rfl
  have hswap : f v none = d.rep i := by
    change f ((m a : G) * u * (m a : G)⁻¹) none = _
    rw [map_mul, map_mul]
    change f (m a : G) (f u (f (m a : G)⁻¹ none)) = _
    have hinv : f (m a : G)⁻¹ none = none := by
      rw [← show (m a⁻¹ : G) = (m a : G)⁻¹ by simp]
      rw [hma, Option.smul_none]
    rw [hinv, hma, ha]
  let t : FreeMatching d.Space := ⟨f v, by rw [pow_two, ← map_mul, hvv, map_one], hnfix v hv⟩
  let K := stabilizer A (d.rep i)
  let B := P.toSubgroup ⊓ (e (d.rep i)).toSubgroup
  have hK (a : A) : a ∈ K ↔ (m a : G) ∈ (e (d.rep i)).toSubgroup := by
    change a • d.rep i = d.rep i ↔ _
    rw [← hma, hmem]
  let eqv : K ≃ B :=
    { toFun := fun k => ⟨m k.val, (m k.val).property, (hK _).1 k.property⟩
      invFun := fun b => ⟨m.symm ⟨b.val, b.property.1⟩, (hK _).2 (by rw [m.apply_symm_apply]; exact b.property.2)⟩
      left_inv := fun k => Subtype.ext (m.symm_apply_apply k.val)
      right_inv := fun b => Subtype.ext (congrArg (fun p : P => (p : G)) (m.apply_symm_apply ⟨b.val, b.property.1⟩)) }
  have hne : P ≠ e (d.rep i) := fun h => by cases e.injective (hbase.trans h)
  have hB := (order2268_suborbit hG P (e (d.rep i)) hne).2
  have hc : Nat.card K = 3 ∨ Nat.card K = 9 := by
    rw [Nat.card_congr eqv]
    exact hB.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have hKI : Function.Injective (toPermHom K d.Space) := by
    intro k l h
    apply Subtype.ext
    apply m.injective
    apply Subtype.ext
    apply hfi
    apply Equiv.ext
    intro x
    rw [hma, hma]
    exact congrArg (fun p : Perm d.Space => p x) h
  have himg (x y : d.Space) (hy : y ∈ orbit K x) : f v y ∈ orbit K (f v x) := by
    obtain ⟨k, rfl⟩ := hy
    let b : G := v * (m k.val : G) * v
    have hb (z : d.Space) : f b z = f v (k.val • (f v z)) := by
      change f (v * (m k.val : G) * v) z = _
      rw [map_mul, map_mul]
      exact congrArg (f v) (hma _ _)
    have hk : k.val • d.rep i = d.rep i := k.property
    have hback : f v (d.rep i) = none := hswap ▸ hsq none
    have hbP : b ∈ P.toSubgroup := by
      rw [← hbase, ← hmem, hb, hswap, hk, hback]
    let a' := m.symm ⟨b, hbP⟩
    have ha' : (m a' : G) = b := congrArg Subtype.val (m.apply_symm_apply ⟨b, hbP⟩)
    have hbQ : b ∈ (e (d.rep i)).toSubgroup := by
      rw [← hmem, hb, hback, Option.smul_none, hswap]
    refine ⟨⟨a', (hK _).2 (ha' ▸ hbQ)⟩, ?_⟩
    change a' • f v x = f v (k.val • x)
    rw [← hma, ha', hb, hsq]
  have hmap : P.toSubgroup.map f = (toPermHom A d.Space).range := by
    ext p
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨m.symm ⟨g, hg⟩, Equiv.ext fun x => ?_⟩
      have hh := hma (m.symm ⟨g, hg⟩) x
      rw [m.apply_symm_apply] at hh
      exact hh.symm
    · rintro ⟨a, rfl⟩
      exact ⟨m a, (m a).property, Equiv.ext (hma a)⟩
  have hr : f.range = (toPermHom A d.Space).range ⊔ zpowers t.val := by
    rw [← Subgroup.map_top, ← order2268_sylow_sup_involution hG P hv,
      Subgroup.map_sup, hmap, MonoidHom.map_zpowers]
  refine ⟨d, i, t, ⟨(Nat.card_congr e).trans (order2268_card_sylow_three hG), hswap,
    moved_orbit hc hKI, fun x y => ⟨himg x y, fun h => ?_⟩⟩,
    ⟨(MonoidHom.ofInjective hfi).trans (MulEquiv.subgroupCongr hr)⟩⟩
  simpa only [hsq] using himg (f v x) (f v y) h

end Erdos1160.Order2268CosetData

/-- info: 'Erdos1160.Order2268CosetData.exists_matching_model' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order2268CosetData.exists_matching_model
