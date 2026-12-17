module

public import Erdos1160.SemidirectExtensionFamily
import all Erdos1160.SemidirectExtensionSection
import Mathlib.Tactic.Group

/-!
# Transition coefficients fixed by the lifted normal factor
-/

@[expose] public section

open SemidirectProduct

namespace GroupExtension.SemidirectSection

variable {N E H T : Type} [Group N] [Group E] [Group H] [Group T]
variable {φ : T →* MulAut H} {S : GroupExtension N E (H ⋊[φ] T)}

/-- The quotient action of two compatible lifts agrees on the normal
factor, so their kernel difference is fixed by that factor. -/
theorem kernelCoordinate_complement_transition_fixed
    (D : S.SemidirectSection) (t z : T) (l : E)
    (hl : S.rightHom l = inr z)
    (hc : ∀ h, l * D.normalLift h = D.normalLift (φ z h) * l)
    (h : H) :
    (S.conjAct.comp D.normalLift) h
      (D.toSection.kernelCoordinate (D.complementLift t * l)) =
      D.toSection.kernelCoordinate (D.complementLift t * l) := by
  let x := D.complementLift t * l
  let y := D.complementLift (t * z)
  let u := (φ (t * z)).symm h
  have hu : φ (t * z) u = h := (φ (t * z)).apply_symm_apply _
  have hx (v : H) : x * D.normalLift v = D.normalLift (φ (t * z) v) * x := by
    change (D.complementLift t * l) * D.normalLift v =
      D.normalLift (φ (t * z) v) * (D.complementLift t * l)
    rw [map_mul, MulAut.mul_apply, mul_assoc, hc, ← mul_assoc, D.commute, mul_assoc]
  have hx' := hx u
  have hy' := D.commute (t * z) u
  rw [hu] at hx' hy'
  have hyInv : y⁻¹ * D.normalLift h = D.normalLift u * y⁻¹ := by
    change y * D.normalLift u = D.normalLift h * y at hy'
    calc
      _ = y⁻¹ * (D.normalLift h * y) * y⁻¹ := by group
      _ = _ := by rw [← hy']; group
  have hright : S.rightHom x = inr (t * z) := by
    change S.rightHom (D.complementLift t * l) = inr (t * z)
    rw [map_mul, D.complementLift_rightHom, hl, map_mul]
  have hcoord : S.inl (D.toSection.kernelCoordinate x) = x * y⁻¹ := by
    rw [inl_kernelCoordinate_eq, hright, D.section_inr]
  change (S.conjAct (D.normalLift h)) (D.toSection.kernelCoordinate x) =
    D.toSection.kernelCoordinate x
  apply S.inl_injective
  rw [S.inl_conjAct_comm, hcoord]
  have hcomm : (x * y⁻¹) * D.normalLift h = D.normalLift h * (x * y⁻¹) := by
    rw [mul_assoc, hyInv, ← mul_assoc, hx', mul_assoc]
  rw [← hcomm, mul_inv_cancel_right]

end GroupExtension.SemidirectSection

namespace Erdos1160

/-- Only the selected rows of fixed transition coefficients are needed when the others equal one. -/
theorem gWith_semidirect_extension_fixed_rows_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H]
    [Group T] [Finite T] [Finite I] (φ : T →* MulAut H)
    (z : I → T) (word : T → FreeGroup I) (hw : ∀ t, FreeGroup.lift z (word t) = t)
    (U : Set T) (A : ((H →* MulAut N) × (I → MulAut N)) → Prop) (C : ℕ)
    (hfixed : ∀ a, A a → Nat.card {n : N // ∀ h : H, a.1 h n = n} ≤ C) :
    gWith (fun E => ∃ S : GroupExtension N E (H ⋊[φ] T), ∃ D : S.SemidirectSection, ∃ l : I → E,
      (∀ i, S.rightHom (l i) = inr (z i)) ∧
        (∀ t, D.complementLift t = FreeGroup.lift l (word t)) ∧
        (∀ i h, l i * D.normalLift h = D.normalLift (φ (z i) h) * l i) ∧
        A (S.conjAct.comp D.normalLift, fun i => S.conjAct (l i)) ∧
        ∀ t ∉ U, ∀ i, D.toSection.kernelCoordinate (D.complementLift t * l i) = 1)
        (Nat.card N * Nat.card (H ⋊[φ] T)) ≤
      Nat.card {f // A f} * C ^ (Nat.card U * Nat.card I) := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (H →* MulAut N) :=
    Finite.of_injective (fun f : H →* MulAut N => (f : H → MulAut N)) DFunLike.coe_injective
  let Q := H ⋊[φ] T
  let P (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E Q, ∃ D : S.SemidirectSection, ∃ l : I → E,
    (∀ i, S.rightHom (l i) = inr (z i)) ∧
      (∀ t, D.complementLift t = FreeGroup.lift l (word t)) ∧
      (∀ i h, l i * D.normalLift h = D.normalLift (φ (z i) h) * l i) ∧
      A (S.conjAct.comp D.normalLift, fun i => S.conjAct (l i)) ∧
      ∀ t ∉ U, ∀ i, D.toSection.kernelCoordinate (D.complementLift t * l i) = 1
  let X := classesWith P (Nat.card N * Nat.card Q)
  let V := {f // A f}
  let Fixed (a : V) := {n : N // ∀ h : H, a.val.1 h n = n}
  let : Fintype V := Fintype.ofFinite _
  let Y := Σ a : V, U → I → Fixed a
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  choose E hP hcls using hrep
  choose S D l hl hv hc hA hskip using hP
  let action (x : X) : V :=
    ⟨((S x).conjAct.comp (D x).normalLift, fun i => (S x).conjAct (l x i)), hA x⟩
  let code (x : X) : Y :=
    ⟨action x, fun t i => ⟨(D x).toSection.kernelCoordinate ((D x).complementLift t * l x i),
      (D x).kernelCoordinate_complement_transition_fixed t (z i) (l x i) (hl x i) (hc x i)⟩⟩
  let forget (y : Y) : ((H →* MulAut N) × (I → MulAut N)) × (U → I → N) :=
    (y.1.val, fun t i => (y.2 t i).val)
  have hinj : Function.Injective code := by
    intro x y h
    have hd := congrArg forget h
    have ha := congrArg Prod.fst hd
    have hf := congrArg Prod.snd hd
    have he := nonempty_mulEquiv_of_semidirect_extension_data (D x) (D y) z word hw
      (l x) (l y) (hl x) (hl y) (hv x) (hv y) (congrArg Prod.fst ha)
      (congrFun (congrArg Prod.snd ha)) (fun t i => by
        by_cases ht : t ∈ U
        · exact congrFun (congrFun hf ⟨t, ht⟩) i
        · rw [hskip x t ht i, hskip y t ht i])
    apply Subtype.ext
    exact (hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y))
  have hcard (a : V) : Nat.card (U → I → Fixed a) ≤ C ^ (Nat.card U * Nat.card I) := by
    rw [Nat.card_fun, Nat.card_fun, ← pow_mul, mul_comm (Nat.card I)]
    exact Nat.pow_le_pow_left (hfixed a.val a.property) _
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card Y := Nat.card_le_card_of_injective code hinj
    _ = ∑ a : V, Nat.card (U → I → Fixed a) := Nat.card_sigma
    _ ≤ ∑ _ : V, C ^ (Nat.card U * Nat.card I) := Finset.sum_le_sum fun a _ => hcard a
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl

/-- A common fixed-set bound limits the choices for every transition
coefficient in a semidirect extension presentation. -/
theorem gWith_semidirect_extension_fixed_transitions_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H]
    [Group T] [Finite T] [Finite I] (φ : T →* MulAut H)
    (z : I → T) (word : T → FreeGroup I) (hw : ∀ t, FreeGroup.lift z (word t) = t)
    (A : ((H →* MulAut N) × (I → MulAut N)) → Prop) (C : ℕ)
    (hfixed : ∀ a, A a → Nat.card {n : N // ∀ h : H, a.1 h n = n} ≤ C) :
    gWith (fun E => ∃ S : GroupExtension N E (H ⋊[φ] T), ∃ D : S.SemidirectSection, ∃ l : I → E,
      (∀ i, S.rightHom (l i) = inr (z i)) ∧
        (∀ t, D.complementLift t = FreeGroup.lift l (word t)) ∧
        (∀ i h, l i * D.normalLift h = D.normalLift (φ (z i) h) * l i) ∧
        A (S.conjAct.comp D.normalLift, fun i => S.conjAct (l i)))
        (Nat.card N * Nat.card (H ⋊[φ] T)) ≤
      Nat.card {f // A f} * C ^ (Nat.card T * Nat.card I) := by
  classical
  have h := gWith_semidirect_extension_fixed_rows_le N H T I φ z word hw Set.univ A C hfixed
  rw [Nat.card_congr (Equiv.Set.univ T)] at h
  refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans h
  rintro _ ⟨E, ⟨hE, S, D, l, hl, hv, hc, ha⟩, rfl⟩
  exact ⟨E, ⟨hE, S, D, l, hl, hv, hc, ha, fun _ ht => (ht trivial).elim⟩, rfl⟩

end Erdos1160
