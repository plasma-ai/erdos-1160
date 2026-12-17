module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Counting central extensions from a presentation

Lift the free generators to the extension. The lifted values of the
relators lie in the kernel and determine the isomorphism class.
-/

@[expose] public section

namespace GroupExtension

variable {N E E' F Q : Type*} [Group N] [Group E] [Group E'] [Group F] [Group Q]

private theorem lifted_mem_range (S : GroupExtension N E Q) {q : F →* Q}
    {u : F →* E} (hu : S.rightHom.comp u = q) (x : q.ker) :
    u (x : F) ∈ S.inl.range := by
  rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  change (S.rightHom.comp u) x = 1
  rw [hu]
  exact x.property

/-- Evaluate the lift of a kernel element in the specified central kernel. -/
@[no_expose] noncomputable def liftedKernel (S : GroupExtension N E Q) {q : F →* Q}
    (u : F →* E) (hu : S.rightHom.comp u = q) : q.ker →* N where
  toFun x := Function.invFun S.inl (u x)
  map_one' := by
    change Function.invFun S.inl (u 1) = 1
    rw [map_one, ← S.inl.map_one, Function.leftInverse_invFun S.inl_injective]
  map_mul' x y := by
    apply S.inl_injective
    change S.inl (Function.invFun S.inl (u ((x : F) * y))) =
      S.inl (Function.invFun S.inl (u x) * Function.invFun S.inl (u y))
    rw [map_mul S.inl,
      (show S.inl (Function.invFun S.inl (u ((x : F) * y))) = u ((x : F) * y) from
        Function.invFun_eq (lifted_mem_range S hu (x * y))),
      Function.invFun_eq (lifted_mem_range S hu x),
      Function.invFun_eq (lifted_mem_range S hu y), map_mul]

theorem inl_liftedKernel (S : GroupExtension N E Q) {q : F →* Q}
    (u : F →* E) (hu : S.rightHom.comp u = q) (x : q.ker) :
    S.inl (S.liftedKernel u hu x) = u (x : F) :=
  Function.invFun_eq (lifted_mem_range S hu x)

private theorem liftedKernel_conj (S : GroupExtension N E Q) {q : F →* Q}
    (u : F →* E) (hu : S.rightHom.comp u = q)
    (hc : ∀ n e, Commute (S.inl n) e) (a : F) (x : q.ker) :
    S.liftedKernel u hu ⟨a * x * a⁻¹, (inferInstance : q.ker.Normal).conj_mem x x.property a⟩ =
      S.liftedKernel u hu x := by
  apply S.inl_injective
  rw [inl_liftedKernel, inl_liftedKernel]
  change u (a * (x : F) * a⁻¹) = u x
  rw [map_mul, map_mul, map_inv, ← S.inl_liftedKernel u hu x,
    (hc (S.liftedKernel u hu x) (u a)).symm.eq, mul_assoc, mul_inv_cancel, mul_one]

private def centralCover (S : GroupExtension N E Q) (u : F →* E)
    (hc : ∀ n e, Commute (S.inl n) e) : F × N →* E where
  toFun z := u z.1 * S.inl z.2
  map_one' := by simp
  map_mul' x y := by
    change u (x.1 * y.1) * S.inl (x.2 * y.2) = (u x.1 * S.inl x.2) * (u y.1 * S.inl y.2)
    rw [map_mul, map_mul, (hc x.2 (u y.1)).symm.mul_mul_mul_comm]

private theorem centralCover_surj (S : GroupExtension N E Q) {q : F →* Q}
    (u : F →* E) (hu : S.rightHom.comp u = q) (hq : Function.Surjective q)
    (hc : ∀ n e, Commute (S.inl n) e) :
    Function.Surjective (centralCover S u hc) := by
  intro e
  obtain ⟨x, hx⟩ := hq (S.rightHom e)
  have hxe : (u x)⁻¹ * e ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv]
    change ((S.rightHom.comp u) x)⁻¹ * S.rightHom e = 1
    rw [hu, hx, inv_mul_cancel]
  obtain ⟨n, hn⟩ := hxe
  exact ⟨(x, n), by change u x * S.inl n = e; rw [hn, mul_inv_cancel_left]⟩

private theorem mem_centralCover_ker_iff (S : GroupExtension N E Q) {q : F →* Q}
    (u : F →* E) (hu : S.rightHom.comp u = q) (hc : ∀ n e, Commute (S.inl n) e)
    (x : F × N) : x ∈ (centralCover S u hc).ker ↔
      ∃ h : x.1 ∈ q.ker, S.liftedKernel u hu ⟨x.1, h⟩ * x.2 = 1 := by
  constructor
  · intro hx
    have he : u x.1 * S.inl x.2 = 1 := hx
    have h : x.1 ∈ q.ker := by
      have hh := congrArg S.rightHom he
      rw [map_mul, S.rightHom_inl, mul_one, map_one] at hh
      change q x.1 = 1
      rw [← hu]
      exact hh
    refine ⟨h, S.inl_injective ?_⟩
    rw [map_mul, S.inl_liftedKernel, map_one]
    exact he
  · rintro ⟨h, hx⟩
    change u x.1 * S.inl x.2 = 1
    rw [← S.inl_liftedKernel u hu ⟨x.1, h⟩, ← map_mul, hx, map_one]

/-- If the lifts agree on the listed relators, the central extensions are isomorphic. -/
theorem nonempty_mulEquiv_of_central_presentation {J : Type*}
    (S : GroupExtension N E Q) (T : GroupExtension N E' Q) (q : F →* Q)
    (hq : Function.Surjective q) (r : J → F) (hr : q.ker = Subgroup.normalClosure (Set.range r))
    (u : F →* E) (v : F →* E') (hu : S.rightHom.comp u = q) (hv : T.rightHom.comp v = q)
    (hcS : ∀ n e, Commute (S.inl n) e) (hcT : ∀ n e, Commute (T.inl n) e)
    (h : ∀ j, S.liftedKernel u hu ⟨r j, hr ▸ Subgroup.subset_normalClosure (Set.mem_range_self j)⟩ =
      T.liftedKernel v hv ⟨r j, hr ▸ Subgroup.subset_normalClosure (Set.mem_range_self j)⟩) :
    Nonempty (E ≃* E') := by
  let f := S.liftedKernel u hu
  let g := T.liftedKernel v hv
  let D := (f.eqLocus g).map q.ker.subtype
  let : D.Normal := ⟨fun z hz a => by
    obtain ⟨x, hx, rfl⟩ := hz
    let y : q.ker := ⟨a * x * a⁻¹, (inferInstance : q.ker.Normal).conj_mem x x.property a⟩
    refine ⟨y, ?_, rfl⟩
    change f y = g y
    exact (S.liftedKernel_conj u hu hcS a x).trans (hx.trans (T.liftedKernel_conj v hv hcT a x).symm)⟩
  have hD : q.ker ≤ D := by
    rw [hr]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨r j, hr ▸ Subgroup.subset_normalClosure (Set.mem_range_self j)⟩, h j, rfl⟩
  have hfg : f = g := by
    ext x
    obtain ⟨y, hy, he⟩ := hD x.property
    exact (Subtype.ext he : y = x) ▸ hy
  let a := centralCover S u hcS
  let b := centralCover T v hcT
  have hab : a.ker = b.ker := by
    ext x
    change x ∈ (centralCover S u hcS).ker ↔ x ∈ (centralCover T v hcT).ker
    rw [S.mem_centralCover_ker_iff u hu hcS, T.mem_centralCover_ker_iff v hv hcT]
    change (∃ ht : x.1 ∈ q.ker, f ⟨x.1, ht⟩ * x.2 = 1) ↔
      (∃ ht : x.1 ∈ q.ker, g ⟨x.1, ht⟩ * x.2 = 1)
    rw [hfg]
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective a (S.centralCover_surj u hu hq hcS)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hab).trans
      (QuotientGroup.quotientKerEquivOfSurjective b (T.centralCover_surj v hv hq hcT)))⟩

/-- Lift each specified free generator to the extension. -/
@[no_expose] noncomputable def freeLift (S : GroupExtension N E Q) {I : Type*}
    (q : FreeGroup I →* Q) : FreeGroup I →* E :=
  FreeGroup.lift (fun i => S.surjInvRightHom (q (FreeGroup.of i)))

theorem rightHom_comp_freeLift (S : GroupExtension N E Q) {I : Type*}
    (q : FreeGroup I →* Q) : S.rightHom.comp (S.freeLift q) = q := by
  apply FreeGroup.ext_hom
  intro i
  change S.rightHom (FreeGroup.lift (fun j => S.surjInvRightHom (q (FreeGroup.of j)))
    (FreeGroup.of i)) = q (FreeGroup.of i)
  rw [FreeGroup.lift_apply_of]
  exact S.surjInvRightHom.rightHom_section _

end GroupExtension

namespace Erdos1160

open CategoryTheory

/-- A central extension of a specified kernel by a specified quotient. -/
def HasCentralExtension (N Q : Type) [Group N] [Group Q] (E : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension N E Q, ∀ n e, Commute (S.inl n) e

/-- For a quotient with an explicit presentation, there is one central
kernel parameter per relator. -/
theorem gWith_central_presentation_le (N Q : Type) [Group N] [Finite N] [Group Q]
    (n : ℕ) {I J : Type} [Finite J] (q : FreeGroup I →* Q) (hq : Function.Surjective q)
    (r : J → FreeGroup I) (hr : q.ker = Subgroup.normalClosure (Set.range r)) :
    gWith (HasCentralExtension N Q) n ≤ Nat.card N ^ Nat.card J := by
  classical
  let X := classesWith (HasCentralExtension N Q) n
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, HasCentralExtension N Q E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hE⟩, hc⟩ := x.property
    exact ⟨E, hE, hc⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension N (E x) Q := (hrep x).choose_spec.1.choose
  have hc (x : X) : ∀ n e, Commute ((S x).inl n) e := (hrep x).choose_spec.1.choose_spec
  let u (x : X) := (S x).freeLift q
  have hu (x : X) : (S x).rightHom.comp (u x) = q := (S x).rightHom_comp_freeLift q
  let code (x : X) (j : J) : N :=
    (S x).liftedKernel (u x) (hu x) ⟨r j, hr ▸ Subgroup.subset_normalClosure (Set.mem_range_self j)⟩
  have hi : Function.Injective code := by
    intro x y h
    have he := GroupExtension.nonempty_mulEquiv_of_central_presentation
      (S x) (S y) q hq r hr (u x) (u y) (hu x) (hu y) (hc x) (hc y) (congrFun h)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  change Nat.card X ≤ Nat.card N ^ Nat.card J
  calc
    _ ≤ Nat.card (J → N) := Nat.card_le_card_of_injective code hi
    _ = _ := Nat.card_fun

/-- info: 'Erdos1160.gWith_central_presentation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_central_presentation_le

end Erdos1160
