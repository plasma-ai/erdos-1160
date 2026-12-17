module

public import Erdos1160.GroupExtensionCount

import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group

/-!
# Extension sections equivariant on both sides of a subgroup
-/

@[expose] public section

namespace GroupExtension

variable {N E Q : Type*} [Group N] [Group E] [Group Q]

/-- Compatible lifts of the double coset representatives give a normalized
section equivariant under the chosen subgroup lift on both sides. -/
theorem exists_biequivariantSection_of_intertwining_lifts
    (S : GroupExtension N E Q) (H : Subgroup Q) (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = h.val)
    (hlift : ∀ x : Q, ∃ t : E, S.rightHom t = x ∧
      ∀ h k : H, h.val * x = x * k.val → α h * t = t * α k) :
    ∃ s : S.Section, s 1 = 1 ∧
      (∀ (h : H) (x : Q), s (h.val * x) = α h * s x) ∧
      (∀ (h : H) (x : Q), s (x * h.val) = s x * α h) := by
  classical
  let D := DoubleCoset.Quotient (H : Set Q) (H : Set Q)
  let dc (x : Q) : D := DoubleCoset.mk H H x
  let rep (d : D) : Q := if d = dc 1 then 1 else d.out
  have hrep (d : D) : dc (rep d) = d := by
    by_cases hd : d = dc 1
    · simp only [rep, ite_eq_left hd]
      exact hd.symm
    · simp only [rep, ite_eq_right hd]
      exact DoubleCoset.out_eq' d
  have hchoose (d : D) : ∃ t : E, S.rightHom t = rep d ∧
      (rep d = 1 → t = 1) ∧
      ∀ h k : H, h.val * rep d = rep d * k.val → α h * t = t * α k := by
    by_cases hd : rep d = 1
    · refine ⟨1, (map_one S.rightHom).trans hd.symm, fun _ => rfl, ?_⟩
      intro h k hk
      have he : h = k := Subtype.ext (by simpa only [hd, mul_one, one_mul] using hk)
      simp only [he, mul_one, one_mul]
    · obtain ⟨t, ht, htk⟩ := hlift (rep d)
      exact ⟨t, ht, fun hd' => (hd hd').elim, htk⟩
  choose lift hlift_card hlift_one hIntertwine using hchoose
  have hcoordinates (x : Q) : ∃ a b : H, x = a.val * rep (dc x) * b.val := by
    obtain ⟨a, ha, b, hb, hab⟩ := (DoubleCoset.eq (H := H) (K := H)).mp (hrep (dc x))
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  choose left right hcoordinates using hcoordinates
  let liftSection (x : Q) : E := α (left x) * lift (dc x) * α (right x)
  have heval (x : Q) (d : D) (a b : H) (hx : x = a.val * rep d * b.val) :
      liftSection x = α a * lift d * α b := by
    have hd : dc x = d := calc
      _ = dc (a.val * rep d * b.val) := congrArg dc hx
      _ = dc (rep d) := by
        change DoubleCoset.mk H H (a.val * rep d * b.val) = DoubleCoset.mk H H (rep d)
        rw [DoubleCoset.mk_mul_mem, DoubleCoset.mk_mem_mul]
      _ = _ := hrep d
    have heq : (left x).val * rep d * (right x).val = a.val * rep d * b.val := calc
      _ = (left x).val * rep (dc x) * (right x).val := by rw [hd]
      _ = x := (hcoordinates x).symm
      _ = _ := hx
    have hk : (a⁻¹ * left x : H).val * rep d = rep d * (b * (right x)⁻¹ : H).val := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc
        _ = a.val⁻¹ * ((left x).val * rep d * (right x).val) * (right x).val⁻¹ := by group
        _ = _ := by rw [heq]; group
    dsimp only [liftSection]
    rw [hd]
    calc
      _ = α a * (α (a⁻¹ * left x) * lift d) * α (right x) := by
        rw [map_mul, map_inv]
        group
      _ = α a * (lift d * α (b * (right x)⁻¹)) * α (right x) := by
        rw [hIntertwine d (a⁻¹ * left x) (b * (right x)⁻¹) hk]
      _ = _ := by rw [map_mul, map_inv]; group
  let s : S.Section := ⟨liftSection, fun x => by
    dsimp only [liftSection]
    rw [map_mul, map_mul, hα, hα, hlift_card]
    exact (hcoordinates x).symm⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · have hone : rep (dc 1) = 1 := by simp only [rep, ite_eq_left rfl]
    have h := heval 1 (dc 1) 1 1 (by simp only [hone, Subgroup.coe_one, mul_one])
    change liftSection 1 = 1
    simpa only [map_one, one_mul, mul_one, hlift_one _ hone] using h
  · intro a x
    have hx : a.val * x = (a * left x : H).val * rep (dc x) * (right x).val := calc
      _ = a.val * ((left x).val * rep (dc x) * (right x).val) :=
        congrArg (a.val * ·) (hcoordinates x)
      _ = _ := by simp only [Subgroup.coe_mul, mul_assoc]
    change liftSection (a.val * x) = α a * liftSection x
    rw [heval (a.val * x) (dc x) (a * left x) (right x) hx]
    simp only [liftSection, map_mul, mul_assoc]
  · intro b x
    have hx : x * b.val = (left x).val * rep (dc x) * (right x * b : H).val := calc
      _ = ((left x).val * rep (dc x) * (right x).val) * b.val :=
        congrArg (· * b.val) (hcoordinates x)
      _ = _ := by simp only [Subgroup.coe_mul, mul_assoc]
    change liftSection (x * b.val) = liftSection x * α b
    rw [heval (x * b.val) (dc x) (left x) (right x * b) hx]
    simp only [liftSection, map_mul, mul_assoc]

end GroupExtension

/-- info: 'GroupExtension.exists_biequivariantSection_of_intertwining_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.exists_biequivariantSection_of_intertwining_lifts
