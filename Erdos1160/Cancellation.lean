module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cancellation of a direct factor of order two

Let `e : G × C₂ ≃* H × C₂` with `G` and `H` finite, and let `z` be the image of
the generator of the second factor. Then `z = (x, t)` with `x` central in `H` and
`x * x = 1`. We build a homomorphism `φ : H × C₂ →* H` whose kernel lies in
`{1, z}`. If `t` is the generator, `φ (h, s) = h * x^s`. If `t = 1`, the second
projection transported through `e` gives a character `ψ` of `H` with
`ψ x` nontrivial, and `φ (h, s) = h * x^(ψ h + s)`. In both cases
`g ↦ φ (e (g, 1))` is injective, so it is an isomorphism `G ≃* H` because
`G` and `H` have the same order.
-/

@[expose] public section

namespace Erdos1160

namespace Cancellation

variable {H : Type} [Group H]

/-- The nontrivial element of the group of order two. -/
abbrev c : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem eq_one_or_eq_c (t : Multiplicative (ZMod 2)) : t = 1 ∨ t = c := by
  revert t
  decide

theorem c_ne_one : c ≠ 1 := by decide

theorem c_mul_c : c * c = 1 := by decide

/-- `sel x t` is `1` when `t = 1` and `x` otherwise. -/
def sel (x : H) (t : Multiplicative (ZMod 2)) : H := if t = 1 then 1 else x

theorem sel_one (x : H) : sel x 1 = 1 := by simp [sel]

theorem sel_c (x : H) : sel x c = x := by simp [sel]

theorem sel_mul {x : H} (hx : x * x = 1) (a b : Multiplicative (ZMod 2)) :
    sel x (a * b) = sel x a * sel x b := by
  rcases eq_one_or_eq_c a with rfl | rfl <;> rcases eq_one_or_eq_c b with rfl | rfl <;>
    simp [sel_one, sel_c, c_mul_c, hx]

theorem sel_comm {x : H} (hx : ∀ h, x * h = h * x) (t : Multiplicative (ZMod 2)) (h : H) :
    sel x t * h = h * sel x t := by
  rcases eq_one_or_eq_c t with rfl | rfl
  · simp [sel_one]
  · simpa [sel_c] using hx h

/-- The homomorphism `(h, s) ↦ h * sel x (χ (h, s))` for a central `x` with `x * x = 1`. -/
def phi {x : H} (hx : ∀ h, x * h = h * x) (hxx : x * x = 1)
    (χ : H × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) :
    H × Multiplicative (ZMod 2) →* H where
  toFun w := w.1 * sel x (χ w)
  map_one' := by simp [sel_one]
  map_mul' a b := by
    simp only [Prod.fst_mul, map_mul, sel_mul hxx]
    rw [mul_assoc, mul_assoc, ← mul_assoc b.1, ← sel_comm hx (χ a) b.1, mul_assoc]

theorem phi_apply {x : H} (hx : ∀ h, x * h = h * x) (hxx : x * x = 1)
    (χ : H × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) (w : H × Multiplicative (ZMod 2)) :
    phi hx hxx χ w = w.1 * sel x (χ w) := rfl

/-- If `w.1 * sel x t = 1`, then `w.1 = sel x t`, since `x * x = 1`. -/
theorem fst_eq_sel {x : H} (hxx : x * x = 1) {a : H} {t : Multiplicative (ZMod 2)}
    (h : a * sel x t = 1) : a = sel x t := by
  have hinv : (sel x t)⁻¹ = sel x t := by
    rcases eq_one_or_eq_c t with rfl | rfl
    · simp [sel_one]
    · rw [sel_c]; exact inv_eq_of_mul_eq_one_right hxx
  rw [← hinv]
  exact eq_inv_of_mul_eq_one_left h

end Cancellation

open Cancellation

/-- A direct factor of order two cancels from finite direct products. The Krull-Remak-Schmidt
theorem gives this too. -/
def DirectFactorCancellation : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    Nonempty (G × Multiplicative (ZMod 2) ≃* H × Multiplicative (ZMod 2)) → Nonempty (G ≃* H)

/-- A direct factor of order two cancels from finite direct products. -/
theorem directFactorCancellation : DirectFactorCancellation := by
  intro G H _ _ _ _ ⟨e⟩
  set z := e (1, c) with hz_def
  -- `z` is central of order two.
  have hzc : ∀ w, z * w = w * z := by
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [hz_def, ← map_mul, ← map_mul]
    congr 1
    ext <;> simp [mul_comm (v.2) c]
  have hzz : z * z = 1 := by
    rw [hz_def, ← map_mul, ← map_one e]
    congr 1
    ext <;> simp [c_mul_c]
  have hz1 : z ≠ 1 := by
    rw [hz_def, ← map_one e, Ne, e.injective.eq_iff]
    intro h
    exact c_ne_one (congrArg Prod.snd h)
  set x := z.1
  have hx : ∀ h, x * h = h * x := fun h => congrArg Prod.fst (hzc (h, 1))
  have hxx : x * x = 1 := congrArg Prod.fst hzz
  -- A character `χ` such that `phi` has kernel inside `{1, z}`.
  have key : ∃ χ : H × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2),
      ∀ w, phi hx hxx χ w = 1 → w = 1 ∨ w = z := by
    rcases eq_one_or_eq_c z.2 with hz2 | hz2
    · -- `z = (x, 1)`: use the second projection transported through `e`.
      let ψ : H →* Multiplicative (ZMod 2) :=
        (MonoidHom.snd G _).comp (e.symm.toMonoidHom.comp (MonoidHom.inl H _))
      have hψx : ψ x = c := by
        have hz : (x, (1 : Multiplicative (ZMod 2))) = z := Prod.ext rfl hz2.symm
        show (e.symm (x, 1)).2 = c
        rw [hz, hz_def, MulEquiv.symm_apply_apply]
      have hx1 : x ≠ 1 := fun h => hz1 (Prod.ext h hz2)
      refine ⟨ψ.comp (MonoidHom.fst H _) * MonoidHom.snd H _, fun w hw => ?_⟩
      rw [phi_apply] at hw
      have hw1 := fst_eq_sel hxx hw
      simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
        MonoidHom.coe_snd] at hw1
      rcases eq_one_or_eq_c (ψ w.1 * w.2) with h | h
      · rw [h, sel_one] at hw1
        rw [hw1, map_one, one_mul] at h
        exact Or.inl (Prod.ext hw1 h)
      · rw [h, sel_c] at hw1
        rw [hw1, hψx] at h
        have h2 : w.2 = 1 := by
          rcases eq_one_or_eq_c w.2 with h' | h'
          · exact h'
          · rw [h', c_mul_c] at h; exact absurd h.symm c_ne_one
        exact Or.inr (Prod.ext hw1 (h2.trans hz2.symm))
    · -- `z = (x, c)`: use the second projection itself.
      refine ⟨MonoidHom.snd H _, fun w hw => ?_⟩
      rw [phi_apply] at hw
      have hw1 := fst_eq_sel hxx hw
      simp only [MonoidHom.coe_snd] at hw1
      rcases eq_one_or_eq_c w.2 with h | h
      · rw [h, sel_one] at hw1
        exact Or.inl (Prod.ext hw1 h)
      · rw [h, sel_c] at hw1
        exact Or.inr (Prod.ext hw1 (h.trans hz2.symm))
  obtain ⟨χ, hχ⟩ := key
  let F : G →* H := (phi hx hxx χ).comp (e.toMonoidHom.comp (MonoidHom.inl G _))
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    intro g hg
    rcases hχ _ hg with h | h
    · have : ((g, 1) : G × Multiplicative (ZMod 2)) = 1 := by
        rw [← map_one e] at h
        exact e.injective h
      exact congrArg Prod.fst this
    · have : ((g, 1) : G × Multiplicative (ZMod 2)) = (1, c) := e.injective h
      exact absurd (congrArg Prod.snd this).symm c_ne_one
  have hcard : Nat.card H ≤ Nat.card G := by
    have h := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, Nat.card_prod] at h
    have h2 : 0 < Nat.card (Multiplicative (ZMod 2)) := Nat.card_pos
    exact (Nat.eq_of_mul_eq_mul_right h2 h).ge
  exact ⟨MulEquiv.ofBijective F (hF.bijective_of_nat_card_le hcard)⟩

end Erdos1160
