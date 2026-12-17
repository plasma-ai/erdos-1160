module

public import Erdos1160.HigmanSimsLeastCoreCover
import all Erdos1160.HigmanSimsIsotropicTupleCount
import all Erdos1160.HigmanSimsLeastCoreCover

/-!
# Short isotropic tuples force binary scalar forms that are sums of two wedges
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
open LinearMap (BilinForm)
local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]

def IsSimsTwoWedgeForm (B : BilinForm 𝔽₂ V) : Prop :=
  ∃ a b c d : Module.Dual 𝔽₂ V, ∀ x y,
    B x y = (a x*b y-a y*b x)+(c x*d y-c y*d x)

private theorem not_wedge_restrict_of_not_twoWedge (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (hB : ¬IsSimsTwoWedgeForm B) (x : V) (hx : B x ≠ 0) :
    ¬IsSimsDecomposableForm (B.restrict (B x).ker) := by
  rintro ⟨a,b,hab⟩
  let f := B x
  let H := f.ker
  obtain ⟨v,hv⟩ := binary_exists_one f hx
  let p : V →ₗ[𝔽₂] H := (LinearMap.id - f.smulRight v).codRestrict H (fun y => by
    change f (y - f y • v) = 0
    simp [hv])
  have hp {y : V} (hy : f y=0) : (p y : V)=y := by
    change y-f y • v=y
    rw [hy,zero_smul,sub_zero]
  let C := B - (B.restrict H).compl₁₂ p p
  have hC (u w : V) : C u w = B u w - B (p u : V) (p w : V) := rfl
  have hAltC : C.IsAlt := fun u => by rw [hC,hAlt.self_eq_zero,hAlt.self_eq_zero,sub_zero]
  have hker (u w : V) (hu : f u=0) (hw : f w=0) : C u w=0 := by rw [hC,hp hu,hp hw,sub_self]
  apply hB
  refine ⟨f,C v,a.comp p,b.comp p,fun u w => ?_⟩
  have h := alternating_eq_wedge_of_vanish_on_hyperplane f C hAltC v hv hker u w
  have h' := hab (p u) (p w)
  change B (p u : V) (p w : V) = a (p u)*b (p w)-a (p w)*b (p u) at h'
  change B u w = _ + (a (p u)*b (p w)-a (p w)*b (p u))
  rw [← h,← h',hC]
  ring

private theorem sixtyFour_radical_le [Finite V] (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (hB : ¬IsSimsTwoWedgeForm B) : 64*Nat.card B.ker ≤ Nat.card V := by
  have hn : B ≠ 0 := by rintro rfl; exact hB ⟨0,0,0,0,by simp⟩
  obtain ⟨x,hx⟩ := exists_nonradical B hn
  have h := double_radical_le_restricted B hAlt x hx
  have h' := sixteen_radical_le (B.restrict (B x).ker) (fun y => hAlt.self_eq_zero y.val)
    (not_wedge_restrict_of_not_twoWedge B hAlt hB x hx)
  have he := card_binary_hyperplane (B x) hx
  omega

/-- Every nonradical first entry leaves a nondecomposable restriction, so the
rank-four tuple bound applies to the remaining entries on a hyperplane. -/
theorem card_simsIsotropicTuple_mul_eight_pow_le [Finite V] (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (hB : ¬IsSimsTwoWedgeForm B) (t : ℕ) : 8^t * Nat.card (SimsIsotropicTuple B t) ≤ 135*(Nat.card V)^t := by
  classical
  induction t with
  | zero => simpa using (card_isotropic_zero B).trans (by decide : 1 ≤ 135)
  | succ t ih =>
    let : Fintype (Nonradical B) := Fintype.ofFinite _
    have hn (x : Nonradical B) : 8^t * Nat.card (SimsIsotropicTuple (B.restrict (B x.val).ker) t) ≤
        15*Nat.card V^t := by
      have h := card_simsIsotropicTuple_mul_four_pow_le (B.restrict (B x.val).ker) (fun y => hAlt.self_eq_zero y.val)
        (not_wedge_restrict_of_not_twoWedge B hAlt hB x.val x.property) t
      calc
        _ = 2^t*(4^t*Nat.card (SimsIsotropicTuple (B.restrict (B x.val).ker) t)) := by
          rw [←Nat.mul_assoc,←Nat.mul_pow]
        _ ≤ _ := (Nat.mul_le_mul_left _ h).trans_eq (by rw [Nat.mul_left_comm,←Nat.mul_pow,card_binary_hyperplane _ x.property])
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Nonradical B))) fun x _ => hn x
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
    rw [card_isotropic_succ B hAlt,pow_succ',pow_succ']
    have hr := Nat.mul_le_mul_left (Nat.card B.ker) ih
    have h := Nat.mul_le_mul_right (Nat.card V^t) (sixtyFour_radical_le B hAlt hB)
    have he := congrArg (fun n => n*Nat.card V^t) (card_radical_add_nonradical B)
    nlinarith

private theorem twoWedge_count_arithmetic {κ r t : ℕ} (hgap : r+10 ≤ 3*t)
    (hcover : 2^t*2^t*2^t ≤ κ*(3*(2^t*2^t))+135*2^r) : 2^(t-2) < κ := by
  by_contra! he
  have ht : 2 ≤ t := by omega
  have hsmall : 4*κ ≤ 2^t := calc
    _ ≤ 4*2^(t-2) := Nat.mul_le_mul_left _ he
    _ = _ := by rw [show 4=(2:ℕ)^2 by decide,←pow_add,Nat.add_sub_of_le ht]
  have hlarge : 1024*2^r ≤ 2^t*2^t*2^t := calc
    _ = 2^(r+10) := by rw [pow_add,Nat.mul_comm]; rfl
    _ ≤ 2^(3*t) := Nat.pow_le_pow_right (by decide) hgap
    _ = _ := by rw [show 3*t=t+t+t by omega,pow_add,pow_add]
  have hp : 0 < 2^t*2^t*2^t := by positivity
  nlinarith only [hcover,hlarge,Nat.mul_le_mul_right (2^t*2^t) hsmall,hp]

variable (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)

def simsTwoWedgeCovectors : Set (Module.Dual 𝔽₂ W) :=
  {l | l ≠ 0 ∧ IsSimsTwoWedgeForm (scalarLeadingForm (K := 𝔽₂) β l)}

theorem card_simsTwoWedgeCovectors_gt [Finite V] [Finite W]
    [Module.Finite 𝔽₂ W] {s t : ℕ} (halt : ∀ x, β x x = 0)
    (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (hmin : ∀ U : Submodule 𝔽₂ V, Submodule.map₂ β U U = ⊤ → s ≤ Module.finrank 𝔽₂ U)
    (ht : t < s) (hgap : Module.finrank 𝔽₂ W + 10 ≤ 3 * t) :
    2 ^ (t - 2) < Nat.card (simsTwoWedgeCovectors β) := by
  classical
  let Good := simsTwoWedgeCovectors β
  let Bad := {l : Module.Dual 𝔽₂ W // l ≠ 0 ∧ ¬IsSimsTwoWedgeForm (scalarLeadingForm (K := 𝔽₂) β l)}
  let D (l : Module.Dual 𝔽₂ W) := SimsIsotropicTuple (scalarLeadingForm (K := 𝔽₂) β l) t
  let P := (Nat.card V) ^ t
  let H := 2 ^ t
  let : Finite (Module.Dual 𝔽₂ W) := Finite.of_injective (fun l : Module.Dual 𝔽₂ W => (l : W → 𝔽₂)) DFunLike.coe_injective
  have hAlt (l : Module.Dual 𝔽₂ W) : (scalarLeadingForm (K := 𝔽₂) β l).IsAlt := by
    intro x
    change l (β x x) = 0
    rw [halt, map_zero]
  let A := (l : Good) × D l.val
  let B := (l : Bad) × D l.val
  let read : A ⊕ B → Fin t → V := Sum.elim (fun x => x.2.val) (fun x => x.2.val)
  have hsurj : Function.Surjective read := by
    intro v
    obtain ⟨l, hl, he⟩ := exists_simsIsotropicCovector_of_short_tuple β hmin ht v
    by_cases hg : IsSimsTwoWedgeForm (scalarLeadingForm (K := 𝔽₂) β l)
    · exact ⟨.inl ⟨⟨l, hl, hg⟩, v, he⟩, rfl⟩
    · exact ⟨.inr ⟨⟨l, hl, hg⟩, v, he⟩, rfl⟩
  have cover : P ≤ Nat.card A + Nat.card B := by
    simpa only [Nat.card_fun, Nat.card_fin, Nat.card_sum] using Nat.card_le_card_of_surjective read hsurj
  have hG : Nat.card A * H ≤ Nat.card Good * (3 * P) := by
    apply scaled_iso_sum
    intro l
    have hn : scalarLeadingForm (K := 𝔽₂) β l.val ≠ 0 := by
      rw [← map_zero (scalarLeadingForm (K := 𝔽₂) β)]
      exact fun hn => l.property.1 (scalarLeadingForm_injective β hspan hn)
    exact (Nat.mul_comm _ _).le.trans (card_simsIsotropicTuple_mul_two_pow_le _ (hAlt _) hn t)
  have hB : Nat.card B * (H * H * H) ≤ Nat.card Bad * (135 * P) := by
    apply scaled_iso_sum
    intro l
    have h := card_simsIsotropicTuple_mul_eight_pow_le _ (hAlt l.val) l.property.2 t
    rw [Nat.mul_comm (8 ^ t)] at h
    simpa only [show (8 : ℕ) = 2 * 2 * 2 by decide, mul_pow] using h
  have hcard : Nat.card Bad ≤ 2 ^ Module.finrank 𝔽₂ W := by
    apply (Nat.card_le_card_of_injective (fun x : Bad => x.val) Subtype.val_injective).trans_eq
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod, Module.finrank_linearMap_self]
  apply twoWedge_count_arithmetic hgap
  have all : (H * H * H) * P ≤ (Nat.card Good * (3 * (H*H)) + 135 * 2 ^ Module.finrank 𝔽₂ W) * P := calc
    _ ≤ (Nat.card A + Nat.card B) * (H * H * H) := (Nat.mul_le_mul_left (H * H * H) cover).trans_eq (Nat.mul_comm _ _)
    _ = (Nat.card A * H) * (H*H) + Nat.card B * (H * H * H) := by ring
    _ ≤ (Nat.card Good * (3 * P)) * (H*H) + (2 ^ Module.finrank 𝔽₂ W) * (135 * P) :=
      Nat.add_le_add (Nat.mul_le_mul_right (H*H) hG) (hB.trans (Nat.mul_le_mul_right _ hcard))
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right all (Nat.pow_pos Nat.card_pos)

end Erdos1160.Higman
