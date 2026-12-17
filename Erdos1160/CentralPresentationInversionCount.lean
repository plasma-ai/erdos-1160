module

public import Erdos1160.CentralPresentationCount
public import Erdos1160.GroupExtensionKernelCount

/-!
# Counting central presentation codes up to inversion

Replacing the kernel marking by its inverse inverts every relator value.
Every nonidentity code therefore accounts for two distinct codes when the
kernel has odd order.
-/

@[expose] public section

open CategoryTheory

namespace GroupExtension

variable {N E F Q : Type} [CommGroup N] [Group E] [Group F] [Group Q]

/-- The kernel values of the relators for a chosen lift. -/
@[no_expose] noncomputable def centralRelatorCode {J : Type*}
    (S : GroupExtension N E Q) {q : F →* Q} (r : J → F)
    (hr : q.ker = Subgroup.normalClosure (Set.range r))
    (u : F →* E) (hu : S.rightHom.comp u = q) (j : J) : N :=
  S.liftedKernel u hu ⟨r j, hr ▸ Subgroup.subset_normalClosure (Set.mem_range_self j)⟩

theorem inl_centralRelatorCode {J : Type*}
    (S : GroupExtension N E Q) {q : F →* Q} (r : J → F)
    (hr : q.ker = Subgroup.normalClosure (Set.range r))
    (u : F →* E) (hu : S.rightHom.comp u = q) (j : J) :
    S.inl (S.centralRelatorCode r hr u hu j) = u (r j) :=
  S.inl_liftedKernel u hu _

private theorem centralRelatorCode_changeKernel_inv {J : Type*}
    (S : GroupExtension N E Q) {q : F →* Q} (r : J → F)
    (hr : q.ker = Subgroup.normalClosure (Set.range r))
    (u : F →* E) (hu : S.rightHom.comp u = q) :
    (Erdos1160.changeKernel (MulEquiv.inv N) S).centralRelatorCode r hr u hu =
      (S.centralRelatorCode r hr u hu)⁻¹ := by
  let T := Erdos1160.changeKernel (MulEquiv.inv N) S
  funext j
  let x : q.ker := ⟨r j, hr ▸ Subgroup.subset_normalClosure (Set.mem_range_self j)⟩
  have htu : T.rightHom.comp u = q := hu
  change T.liftedKernel u htu x = (S.liftedKernel u hu x)⁻¹
  apply T.inl_injective
  rw [T.inl_liftedKernel u htu x]
  change u (x : F) = S.inl (((S.liftedKernel u hu x)⁻¹)⁻¹)
  rw [inv_inv, S.inl_liftedKernel]

end GroupExtension

namespace Erdos1160

private theorem twice_card_le_of_inversion {X C : Type*} [Group C] [Finite X] [Finite C]
    (c : X → C) (hinj : Function.Injective c) (cinv : ∀ x y, c x = (c y)⁻¹ → x = y)
    (hfixed : ∀ a : C, a = a⁻¹ → a = 1) :
    2 * Nat.card X ≤ Nat.card C + 1 := by
  classical
  let X₀ := {x : X // c x = 1}
  let X₁ := {x : X // c x ≠ 1}
  let C₀ := {a : C // a = 1}
  let C₁ := {a : C // a ≠ 1}
  let f (p : X₁ × Bool) : C₁ :=
    ⟨if p.2 then (c p.1.val)⁻¹ else c p.1.val, by
      split_ifs <;> simpa using p.1.property⟩
  have hf : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    have he := congrArg Subtype.val h
    cases a <;> cases b
    · exact Prod.ext (Subtype.ext (hinj he)) rfl
    · have hxy := cinv x.val y.val he
      exact (x.property (hfixed _ (he.trans (congrArg (fun z => (c z)⁻¹) hxy.symm)))).elim
    · have hxy := cinv y.val x.val he.symm
      exact (y.property (hfixed _ (he.symm.trans (congrArg (fun z => (c z)⁻¹) hxy.symm)))).elim
    · exact Prod.ext (Subtype.ext (hinj (inv_injective he))) rfl
  let : Subsingleton X₀ := ⟨fun x y => Subtype.ext (hinj (x.property.trans y.property.symm))⟩
  have hx₀ : Nat.card X₀ ≤ 1 :=
    (Nat.card_le_card_of_injective (fun _ : X₀ => ()) fun _ _ _ => Subsingleton.elim _ _).trans_eq
      Nat.card_unique
  have hx : Nat.card X₀ + Nat.card X₁ = Nat.card X := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun x : X => c x = 1))
  have hc : Nat.card C₀ + Nat.card C₁ = Nat.card C := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun a : C => a = 1))
  let : Unique C₀ := ⟨⟨1, rfl⟩, fun a => Subtype.ext a.property⟩
  have hc₀ : Nat.card C₀ = 1 := Nat.card_unique
  have hbound := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; decide] at hbound
  omega

/-- Admissible relator codes closed under inverting the kernel bound twice the
number of central extension classes by one more than the code count. -/
theorem twice_gWith_central_presentation_le {N Q : Type} [CommGroup N] [Finite N] [Group Q]
    {I J : Type} [Finite J] (n : ℕ) (q : FreeGroup I →* Q) (hq : Function.Surjective q)
    (r : J → FreeGroup I) (hr : q.ker = Subgroup.normalClosure (Set.range r))
    (R : Subgroup (J → N)) (hfixed : ∀ a : N, a = a⁻¹ → a = 1)
    (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ S : GroupExtension N E Q, ∃ u : FreeGroup I →* E,
        ∃ hu : S.rightHom.comp u = q, (∀ a e, Commute (S.inl a) e) ∧
          S.centralRelatorCode r hr u hu ∈ R) :
    2 * gWith P n ≤ Nat.card R + 1 := by
  classical
  let X := classesWith P n
  let : Finite X := (classesWith_finite P n).to_subtype
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, ∃ S : GroupExtension N E Q,
      ∃ u : FreeGroup I →* E, ∃ hu : S.rightHom.comp u = q,
        (∀ a e, Commute (S.inl a) e) ∧ S.centralRelatorCode r hr u hu ∈ R ∧ cls E = x.val := by
    obtain ⟨E, ⟨hE, hP⟩, hcls⟩ := x.property
    obtain ⟨S, u, hu, hc, hR⟩ := hcover E hE hP
    exact ⟨E, S, u, hu, hc, hR, hcls⟩
  choose E S u hu hc hR hcls using hrep
  let c (x : X) : R := ⟨(S x).centralRelatorCode r hr (u x) (hu x), hR x⟩
  have hinj : Function.Injective c := by
    intro x y h
    have he := GroupExtension.nonempty_mulEquiv_of_central_presentation
      (S x) (S y) q hq r hr (u x) (u y) (hu x) (hu y) (hc x) (hc y)
      (congrFun (congrArg Subtype.val h))
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y)))
  have hinv (x y : X) (h : c x = (c y)⁻¹) : x = y := by
    let T := changeKernel (MulEquiv.inv N) (S y)
    have hcT (a : N) (e : E y) : Commute (T.inl a) e := hc y a⁻¹ e
    have heval : (S x).centralRelatorCode r hr (u x) (hu x) =
        T.centralRelatorCode r hr (u y) (hu y) := by
      dsimp only [T]
      rw [GroupExtension.centralRelatorCode_changeKernel_inv]
      exact congrArg Subtype.val h
    have he := GroupExtension.nonempty_mulEquiv_of_central_presentation
      (S x) T q hq r hr (u x) (u y) (hu x) (hu y) (hc x) hcT (congrFun heval)
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y)))
  have hfixed' (a : R) (ha : a = a⁻¹) : a = 1 := by
    apply Subtype.ext
    funext j
    exact hfixed _ (congrFun (congrArg Subtype.val ha) j)
  exact twice_card_le_of_inversion c hinj hinv hfixed'

end Erdos1160

/-- info: 'Erdos1160.twice_gWith_central_presentation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twice_gWith_central_presentation_le
