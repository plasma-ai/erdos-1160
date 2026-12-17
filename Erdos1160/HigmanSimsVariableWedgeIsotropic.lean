module

public import Erdos1160.HigmanSimsTwoWedgeIsotropic
import all Erdos1160.HigmanSimsIsotropicTupleCount
import all Erdos1160.HigmanSimsLeastCoreCover

/-!
# Isotropic tuple bounds for an arbitrary number of binary wedges
-/

@[expose] public section
set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
open LinearMap (BilinForm)
local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

universe u

variable {V : Type u} [AddCommGroup V] [Module 𝔽₂ V]

/-- A scalar alternating form with a presentation by k wedges. Zero wedges permit padding. -/
def IsSimsWedgeSum (k : ℕ) (B : BilinForm 𝔽₂ V) : Prop :=
  ∃ a b : Fin k → Module.Dual 𝔽₂ V, ∀ x y,
    B x y = ∑ i, (a i x * b i y - a i y * b i x)

private theorem zero_wedgeSum (k : ℕ) : IsSimsWedgeSum k (0 : BilinForm 𝔽₂ V) :=
  ⟨0, 0, by simp⟩

/-- Pull back the wedges on the hyperplane along a projection. The difference
vanishes on pairs from the hyperplane and contributes one additional wedge. -/
private theorem not_wedgeSum_restrict {k : ℕ} (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (hB : ¬ IsSimsWedgeSum (k + 1) B) (x : V) (hx : B x ≠ 0) :
    ¬ IsSimsWedgeSum k (B.restrict (B x).ker) := by
  rintro ⟨a, b, hab⟩
  let f := B x
  let H := f.ker
  obtain ⟨v, hv⟩ := binary_exists_one f hx
  let p : V →ₗ[𝔽₂] H := (LinearMap.id - f.smulRight v).codRestrict H (fun y => by
    change f (y - f y • v) = 0
    simp [hv])
  have hp {y : V} (hy : f y = 0) : (p y : V) = y := by
    change y - f y • v = y
    rw [hy, zero_smul, sub_zero]
  let C := B - (B.restrict H).compl₁₂ p p
  have hC (u w : V) : C u w = B u w - B (p u : V) (p w : V) := rfl
  have hAltC : C.IsAlt := fun u => by rw [hC, hAlt.self_eq_zero, hAlt.self_eq_zero, sub_zero]
  have hker (u w : V) (hu : f u = 0) (hw : f w = 0) : C u w = 0 := by
    rw [hC, hp hu, hp hw, sub_self]
  apply hB
  refine ⟨Fin.cons f (fun i => (a i).comp p), Fin.cons (C v) (fun i => (b i).comp p), ?_⟩
  intro u w
  rw [Fin.sum_univ_succ]
  change B u w = (f u * C v w - f w * C v u) +
    ∑ i, (a i (p u) * b i (p w) - a i (p w) * b i (p u))
  rw [← alternating_eq_wedge_of_vanish_on_hyperplane f C hAltC v hv hker u w,
    ← hab (p u) (p w), hC]
  change B u w = (B u w - B (p u : V) (p w : V)) + B (p u : V) (p w : V)
  ring

/-- The radical of a form outside the k-wedge class has index at least four
to the power k+1. The recursion uses the restriction to an orthogonal hyperplane. -/
theorem simsWedgeSum_radical_le (k : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module 𝔽₂ V] [Finite V] (B : BilinForm 𝔽₂ V),
      B.IsAlt → ¬ IsSimsWedgeSum k B → (2 ^ (k + 1)) ^ 2 * Nat.card B.ker ≤ Nat.card V := by
  induction k with
  | zero =>
    intro V _ _ _ B hAlt hB
    exact four_radical_le B hAlt (fun he => hB (he.symm ▸ zero_wedgeSum 0))
  | succ k ih =>
    intro V _ _ _ B hAlt hB
    have hn : B ≠ 0 := fun he => hB (he.symm ▸ zero_wedgeSum _)
    obtain ⟨x, hx⟩ := exists_nonradical B hn
    have h := ih (B x).ker (B.restrict (B x).ker) (fun y => hAlt.self_eq_zero y.val)
      (not_wedgeSum_restrict B hAlt hB x hx)
    have h' := Nat.mul_le_mul_left ((2 ^ (k + 1)) ^ 2) (double_radical_le_restricted B hAlt x hx)
    have he := card_binary_hyperplane (B x) hx
    rw [pow_succ (2 : ℕ) (k + 1)]
    nlinarith only [h, h', he]

/-- The product of the binary symplectic factors for the tuple bound. -/
def simsIsotropicFactor : ℕ → ℕ
  | 0 => 1
  | b + 1 => (2 ^ (b + 1) + 1) * simsIsotropicFactor b

private theorem factor_pos (b : ℕ) : 0 < simsIsotropicFactor b := by
  induction b with
  | zero => decide
  | succ b ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- The nonradical branch restricts to the preceding wedge class. The radical
branch uses the same bound at tuple length t. -/
theorem card_simsIsotropicTuple_wedgeSum_le (k : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module 𝔽₂ V] [Finite V] (B : BilinForm 𝔽₂ V),
      B.IsAlt → ¬ IsSimsWedgeSum k B → ∀ t : ℕ,
      (2 ^ (k + 1)) ^ t * Nat.card (SimsIsotropicTuple B t) ≤
        simsIsotropicFactor (k + 1) * Nat.card V ^ t := by
  induction k with
  | zero =>
    intro V _ _ _ B hAlt hB t
    exact card_simsIsotropicTuple_mul_two_pow_le B hAlt (fun he => hB (he.symm ▸ zero_wedgeSum 0)) t
  | succ k prev =>
    intro V _ _ _ B hAlt hB t
    classical
    let L := 2 ^ (k + 1 + 1)
    let K := simsIsotropicFactor (k + 1)
    change L ^ t * Nat.card (SimsIsotropicTuple B t) ≤ ((L + 1) * K) * Nat.card V ^ t
    induction t with
    | zero =>
      simpa using (card_isotropic_zero B).trans (show 1 ≤ (L + 1) * K from
        Nat.mul_pos (Nat.succ_pos _) (factor_pos _))
    | succ t ih =>
      let : Fintype (Nonradical B) := Fintype.ofFinite _
      have hn (x : Nonradical B) :
          L ^ t * Nat.card (SimsIsotropicTuple (B.restrict (B x.val).ker) t) ≤ K * Nat.card V ^ t := by
        have h := prev (B x.val).ker (B.restrict (B x.val).ker) (fun y => hAlt.self_eq_zero y.val)
          (not_wedgeSum_restrict B hAlt hB x.val x.property) t
        have hL : L = 2 * 2 ^ (k + 1) := pow_succ' _ _
        calc
          _ = 2 ^ t * ((2 ^ (k + 1)) ^ t * Nat.card (SimsIsotropicTuple (B.restrict (B x.val).ker) t)) := by
            rw [hL, mul_pow, Nat.mul_assoc]
          _ ≤ _ := (Nat.mul_le_mul_left _ h).trans_eq (by
            rw [Nat.mul_left_comm, ← Nat.mul_pow, card_binary_hyperplane _ x.property])
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Nonradical B))) fun x _ => hn x
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card] at hsum
      have hstep := Nat.mul_le_mul_left L (Nat.add_le_add (Nat.mul_le_mul_left (Nat.card B.ker) ih) hsum)
      have hrad := Nat.mul_le_mul_right (K * Nat.card V ^ t) (simsWedgeSum_radical_le (k + 1) V B hAlt hB)
      change L ^ 2 * Nat.card B.ker * (K * Nat.card V ^ t) ≤ Nat.card V * (K * Nat.card V ^ t) at hrad
      have hcard := congrArg (fun n => n * (L * K * Nat.card V ^ t)) (card_radical_add_nonradical B)
      rw [card_isotropic_succ B hAlt, pow_succ', pow_succ']
      nlinarith only [hstep, hrad, hcard]

end Erdos1160.Higman
