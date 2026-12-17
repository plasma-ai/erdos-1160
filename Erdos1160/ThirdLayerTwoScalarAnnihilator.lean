module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.Prod

import Erdos1160.HigmanBinaryRankOnePencil
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

/-!
# Scalar actions annihilating the two visible square coordinates
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem binary_values (x : 𝔽₂) : x = 0 ∨ x = 1 := by
  exact (show ∀ a : 𝔽₂, a = 0 ∨ a = 1 by decide) x

private theorem eq_of_binary_add_zero {a b : 𝔽₂} (h : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = b := by rw [← add_assoc, h, zero_add]

private theorem affine_gate_linear_part {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    (l p : U →ₗ[𝔽₂] 𝔽₂) (δ b : 𝔽₂) (hgate : ∃ v, l v + δ = 1)
    (h : ∀ u, (b + p u) * (l u + δ) = 0) : ∃ a : 𝔽₂, p = a • l := by
  obtain ⟨v, hv⟩ := hgate
  have hpv : b + p v = 0 := by simpa only [hv, mul_one] using h v
  have hker (u : U) (hu : l u = 0) : p u = 0 := by
    have hg : l (v + u) + δ = 1 := by rw [map_add, hu, add_zero, hv]
    have hp := h (v + u)
    rw [hg, mul_one, map_add, ← add_assoc, hpv, zero_add] at hp
    exact hp
  by_cases hl : l = 0
  · refine ⟨0, LinearMap.ext fun u => ?_⟩
    simpa only [zero_smul, LinearMap.zero_apply] using hker u (by rw [hl]; rfl)
  · obtain ⟨w, hw⟩ := exists_binary_evaluation_one l hl
    refine ⟨p w, LinearMap.ext fun u => ?_⟩
    rcases binary_values (l u) with hu | hu
    · simp only [LinearMap.smul_apply, hu, smul_zero]
      exact hker u hu
    · have hg : l (u + w) = 0 := by rw [map_add, hu, hw]; decide
      have hp := hker (u + w) hg
      rw [map_add] at hp
      simp only [LinearMap.smul_apply, hu, smul_eq_mul, mul_one]
      exact eq_of_binary_add_zero hp

private theorem affine_gate_absent {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    {l : U →ₗ[𝔽₂] 𝔽₂} {δ : 𝔽₂} (h : ¬ ∃ v, l v + δ = 1) : l = 0 ∧ δ = 0 := by
  have hz (u : U) : l u + δ = 0 :=
    (binary_values (l u + δ)).resolve_right fun hu => h ⟨u, hu⟩
  have hδ : δ = 0 := by simpa only [map_zero, zero_add] using hz 0
  exact ⟨LinearMap.ext fun u => by simpa only [hδ, add_zero, LinearMap.zero_apply] using hz u, hδ⟩

private theorem affine_gate_constant {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    {l p : U →ₗ[𝔽₂] 𝔽₂} {δ b c : 𝔽₂} (hg : ∃ v, l v + δ = 1)
    (hb : ∀ u, (b + p u) * (l u + δ) = 0) (hc : ∀ u, (c + p u) * (l u + δ) = 0) :
    b = c := by
  obtain ⟨v, hv⟩ := hg
  have h₁ := hb v
  have h₂ := hc v
  rw [hv, mul_one] at h₁ h₂
  exact add_right_cancel (h₁.trans h₂.symm)

private theorem mul_eval_eq_of_smul {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    {l p : U →ₗ[𝔽₂] 𝔽₂} (h : ∃ a : 𝔽₂, p = a • l) (u : U) : p u * l u = p u := by
  obtain ⟨a, rfl⟩ := h
  rcases binary_values (l u) with hu | hu <;>
    simp only [LinearMap.smul_apply, hu, smul_zero, mul_zero, mul_one]

private theorem first_linear_part_zero {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    {α β l m : U →ₗ[𝔽₂] 𝔽₂}
    (hβ : ∃ b : 𝔽₂, β = b • (l + m)) (hγ : ∃ b : 𝔽₂, α + β = b • m)
    (h : ∀ u, α u * m u + β u * l u = 0) :
    α = 0 := by
  apply LinearMap.ext
  intro u
  have h₁ := mul_eval_eq_of_smul hβ u
  have h₂ := mul_eval_eq_of_smul hγ u
  simp only [LinearMap.add_apply] at h₁ h₂
  have h₃ : (α u + β u) + β u = 0 := by
    calc
      _ = (α u + β u) * m u + β u * (l u + m u) := by rw [h₁, h₂]
      _ = (α u * m u + β u * l u) + (β u * m u + β u * m u) := by ring
      _ = 0 := by rw [h, CharTwo.add_self_eq_zero, add_zero]
  rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h₃

/-- Pairs of scalar linear actions on the two active coordinates and their common kernel. -/
abbrev TwoVisibleScalarActions (U : Type*) [AddCommGroup U] [Module 𝔽₂ U] :=
  (((𝔽₂ × 𝔽₂) × U) →ₗ[𝔽₂] 𝔽₂) × (((𝔽₂ × 𝔽₂) × U) →ₗ[𝔽₂] 𝔽₂)

private theorem binary_action_ext {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    {F G : ((𝔽₂ × 𝔽₂) × U) →ₗ[𝔽₂] 𝔽₂}
    (hX : F ((1, 0), 0) = G ((1, 0), 0)) (hY : F ((0, 1), 0) = G ((0, 1), 0))
    (hU : F.comp (LinearMap.inr 𝔽₂ (𝔽₂ × 𝔽₂) U) = G.comp (LinearMap.inr 𝔽₂ (𝔽₂ × 𝔽₂) U)) :
    F = G := by
  apply LinearMap.ext
  rintro ⟨⟨x, y⟩, u⟩
  let X : (𝔽₂ × 𝔽₂) × U := ((1, 0), 0)
  let Y : (𝔽₂ × 𝔽₂) × U := ((0, 1), 0)
  let Z := LinearMap.inr 𝔽₂ (𝔽₂ × 𝔽₂) U
  have hxy : ((x, y), u) = x • X + y • Y + Z u := by
    change ((x, y), u) = ((x * 1 + y * 0 + 0, x * 0 + y * 1 + 0), x • 0 + y • 0 + u)
    simp
  rw [hxy]
  simp only [map_add, map_smul, show F X = G X from hX, show F Y = G Y from hY,
    show F (Z u) = G (Z u) from LinearMap.congr_fun hU u]

private theorem card_le_eight_of_binary_injection {S : Type*}
    (f : S → 𝔽₂ × 𝔽₂ × 𝔽₂) (hf : Function.Injective f) : Nat.card S ≤ 8 := by
  simpa only [Nat.card_prod, Nat.card_zmod] using Nat.card_le_card_of_injective f hf

/-- The two-coordinate scalar actions whose product with the visible square
values vanishes form a submodule. -/
def twoVisibleSquareAnnihilator {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    (q₀ q₁ : (𝔽₂ × 𝔽₂) × U → 𝔽₂) : Submodule 𝔽₂ (TwoVisibleScalarActions U) where
  carrier := {p | ∀ v, p.1 v * q₀ v + p.2 v * q₁ v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb v
    have h₁ := ha v
    have h₂ := hb v
    change (a.1 v + b.1 v) * q₀ v + (a.2 v + b.2 v) * q₁ v = 0
    rw [show (a.1 v + b.1 v) * q₀ v + (a.2 v + b.2 v) * q₁ v =
      (a.1 v * q₀ v + a.2 v * q₁ v) + (b.1 v * q₀ v + b.2 v * q₁ v) by ring, h₁, h₂, add_zero]
  smul_mem' := by
    intro s a ha v
    change (s * a.1 v) * q₀ v + (s * a.2 v) * q₁ v = 0
    rw [mul_assoc, mul_assoc, ← mul_add, ha v, mul_zero]

/-- With a spanning visible square map in rank-two normal form, at most
eight pairs of scalar actions annihilate the two visible coordinates. -/
theorem card_twoVisibleSquareAnnihilator_le_eight {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    (q₀ q₁ : (𝔽₂ × 𝔽₂) × U → 𝔽₂)
    (l₀ l₁ m : U →ₗ[𝔽₂] 𝔽₂) (c e f : 𝔽₂)
    (hq : ∀ u : U,
      (q₀ ((0, 0), u), q₁ ((0, 0), u)) = (l₀ u, l₁ u) ∧
      (q₀ ((1, 0), u), q₁ ((1, 0), u)) = (0, l₁ u + m u + e) ∧
      (q₀ ((0, 1), u), q₁ ((0, 1), u)) = (l₀ u + m u + c, 0) ∧
      (q₀ ((1, 1), u), q₁ ((1, 1), u)) = (m u + f, m u + f))
    (hspan : Submodule.span 𝔽₂ (Set.range fun v => (q₀ v, q₁ v)) = ⊤) :
    Nat.card (twoVisibleSquareAnnihilator q₀ q₁) ≤ 8 := by
  classical
  let V := (𝔽₂ × 𝔽₂) × U
  let X : V := ((1, 0), 0)
  let Y : V := ((0, 1), 0)
  let Z := LinearMap.inr 𝔽₂ (𝔽₂ × 𝔽₂) U
  let S := twoVisibleSquareAnnihilator q₀ q₁
  let a (p : S) := p.val.1 X
  let b (p : S) := p.val.1 Y
  let s (p : S) := p.val.2 X
  let z (p : S) := p.val.1 (X + Y) + p.val.2 (X + Y)
  let α (p : S) := p.val.1.comp Z
  let β (p : S) := p.val.2.comp Z
  have extS {p p' : S} (ha : a p = a p') (hb : b p = b p') (hs : s p = s p')
      (hz : z p = z p') (hα : α p = α p') (hβ : β p = β p') : p = p' := by
    have ht : p.val.2 Y = p'.val.2 Y := by
      change p.val.1 (X + Y) + p.val.2 (X + Y) =
        p'.val.1 (X + Y) + p'.val.2 (X + Y) at hz
      simp only [map_add] at hz
      change p.val.1 X = p'.val.1 X at ha
      change p.val.1 Y = p'.val.1 Y at hb
      change p.val.2 X = p'.val.2 X at hs
      rw [ha, hb, hs] at hz
      exact add_left_cancel (add_left_cancel hz)
    exact Subtype.ext (Prod.ext (binary_action_ext ha hb hα) (binary_action_ext hs ht hβ))
  have h00 (p : S) (u : U) : α p u * l₀ u + β p u * l₁ u = 0 := by
    have h := p.property ((0, 0), u)
    change p.val.1 ((0, 0), u) * q₀ ((0, 0), u) + p.val.2 ((0, 0), u) * q₁ ((0, 0), u) = 0 at h
    have h₀ : q₀ ((0, 0), u) = l₀ u := congrArg Prod.fst (hq u).1
    have h₁ : q₁ ((0, 0), u) = l₁ u := congrArg Prod.snd (hq u).1
    rw [h₀, h₁] at h
    exact h
  have h10 (p : S) (u : U) : (s p + β p u) * ((l₁ + m) u + e) = 0 := by
    have h := p.property ((1, 0), u)
    change p.val.1 ((1, 0), u) * q₀ ((1, 0), u) + p.val.2 ((1, 0), u) * q₁ ((1, 0), u) = 0 at h
    have h₀ : q₀ ((1, 0), u) = 0 := congrArg Prod.fst (hq u).2.1
    have h₁ : q₁ ((1, 0), u) = l₁ u + m u + e := congrArg Prod.snd (hq u).2.1
    rw [h₀, h₁, mul_zero, zero_add] at h
    have hx : ((1, 0), u) = X + Z u := by
      change ((1, 0), u) = ((1 + 0, 0 + 0), 0 + u)
      simp
    rw [hx, map_add] at h
    exact h
  have h01 (p : S) (u : U) : (b p + α p u) * ((l₀ + m) u + c) = 0 := by
    have h := p.property ((0, 1), u)
    change p.val.1 ((0, 1), u) * q₀ ((0, 1), u) + p.val.2 ((0, 1), u) * q₁ ((0, 1), u) = 0 at h
    have h₀ : q₀ ((0, 1), u) = l₀ u + m u + c := congrArg Prod.fst (hq u).2.2.1
    have h₁ : q₁ ((0, 1), u) = 0 := congrArg Prod.snd (hq u).2.2.1
    rw [h₀, h₁, mul_zero, add_zero] at h
    have hy : ((0, 1), u) = Y + Z u := by
      change ((0, 1), u) = ((0 + 0, 1 + 0), 0 + u)
      simp
    rw [hy, map_add] at h
    exact h
  have h11 (p : S) (u : U) : (z p + (α p + β p) u) * (m u + f) = 0 := by
    have h := p.property ((1, 1), u)
    change p.val.1 ((1, 1), u) * q₀ ((1, 1), u) + p.val.2 ((1, 1), u) * q₁ ((1, 1), u) = 0 at h
    have h₀ : q₀ ((1, 1), u) = m u + f := congrArg Prod.fst (hq u).2.2.2
    have h₁ : q₁ ((1, 1), u) = m u + f := congrArg Prod.snd (hq u).2.2.2
    rw [h₀, h₁, ← add_mul] at h
    have hx : ((1, 1), u) = X + Y + Z u := by
      change ((1, 1), u) = ((1 + 0 + 0, 0 + 1 + 0), 0 + 0 + u)
      simp
    simp only [hx, map_add] at h
    change (z p + (α p u + β p u)) * (m u + f) = 0
    dsimp only [z, α, β, LinearMap.comp_apply]
    simp only [map_add]
    convert h using 1
    ring
  have no_line (L : (𝔽₂ × 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (hL : L ≠ 0)
      (h : ∀ u, L (l₀ u, l₁ u) = 0 ∧ L (0, l₁ u + m u + e) = 0 ∧
        L (l₀ u + m u + c, 0) = 0 ∧ L (m u + f, m u + f) = 0) : False := by
    apply hL
    have hle : Submodule.span 𝔽₂ (Set.range fun v => (q₀ v, q₁ v)) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨⟨x, y⟩, u⟩, rfl⟩
      apply LinearMap.mem_ker.mpr
      change L (q₀ ((x, y), u), q₁ ((x, y), u)) = 0
      rcases binary_values x with rfl | rfl <;> rcases binary_values y with rfl | rfl
      · rw [(hq u).1]
        exact (h u).1
      · rw [(hq u).2.2.1]
        exact (h u).2.2.1
      · rw [(hq u).2.1]
        exact (h u).2.1
      · rw [(hq u).2.2.2]
        exact (h u).2.2.2
    rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
    exact hle
  let G₀₁ := ∃ v, (l₀ + m) v + c = 1
  let G₁₀ := ∃ v, (l₁ + m) v + e = 1
  let G₁₁ := ∃ v, m v + f = 1
  have absent₀₁ (h : ¬ G₀₁) : l₀ = m ∧ c = 0 := by
    obtain ⟨h₁, h₂⟩ := affine_gate_absent h
    exact ⟨LinearMap.ext fun u => eq_of_binary_add_zero (LinearMap.congr_fun h₁ u), h₂⟩
  have absent₁₀ (h : ¬ G₁₀) : l₁ = m ∧ e = 0 := by
    obtain ⟨h₁, h₂⟩ := affine_gate_absent h
    exact ⟨LinearMap.ext fun u => eq_of_binary_add_zero (LinearMap.congr_fun h₁ u), h₂⟩
  have both_axes_present (h₀₁ : ¬ G₀₁) (h₁₀ : ¬ G₁₀) : False := by
    obtain ⟨h₀, hc⟩ := absent₀₁ h₀₁
    obtain ⟨h₁, he⟩ := absent₁₀ h₁₀
    let L := LinearMap.fst 𝔽₂ 𝔽₂ 𝔽₂ + LinearMap.snd 𝔽₂ 𝔽₂ 𝔽₂
    have hL : L ≠ 0 := by
      intro h
      have heq := LinearMap.congr_fun h (1, 0)
      change (1 : 𝔽₂) + 0 = 0 at heq
      exact one_ne_zero (by simpa only [add_zero] using heq)
    apply no_line L hL
    intro u
    simp only [L, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, h₀, h₁, hc, he,
      CharTwo.add_self_eq_zero, and_self]
  have first_or_diagonal (h₀₁ : ¬ G₀₁) (h₁₁ : ¬ G₁₁) : False := by
    obtain ⟨h₀, hc⟩ := absent₀₁ h₀₁
    obtain ⟨hm, hf⟩ := affine_gate_absent h₁₁
    let L := LinearMap.fst 𝔽₂ 𝔽₂ 𝔽₂
    have hL : L ≠ 0 := by
      intro h
      exact one_ne_zero (LinearMap.congr_fun h (1, 0))
    apply no_line L hL
    intro u
    simp only [L, LinearMap.fst_apply, h₀, hm, hc, hf, LinearMap.zero_apply, zero_add, and_self]
  have second_or_diagonal (h₁₀ : ¬ G₁₀) (h₁₁ : ¬ G₁₁) : False := by
    obtain ⟨h₁, he⟩ := absent₁₀ h₁₀
    obtain ⟨hm, hf⟩ := affine_gate_absent h₁₁
    let L := LinearMap.snd 𝔽₂ 𝔽₂ 𝔽₂
    have hL : L ≠ 0 := by
      intro h
      exact one_ne_zero (LinearMap.congr_fun h (0, 1))
    apply no_line L hL
    intro u
    simp only [L, LinearMap.snd_apply, h₁, hm, he, hf, LinearMap.zero_apply, zero_add, and_self]
  have const₀₁ (hg : G₀₁) {p p' : S} (h : α p = α p') : b p = b p' :=
    affine_gate_constant hg (h01 p) (by rw [h]; exact h01 p')
  have const₁₀ (hg : G₁₀) {p p' : S} (h : β p = β p') : s p = s p' :=
    affine_gate_constant hg (h10 p) (by rw [h]; exact h10 p')
  have const₁₁ (hg : G₁₁) {p p' : S} (hα : α p = α p') (hβ : β p = β p') : z p = z p' :=
    affine_gate_constant hg (h11 p) (by rw [hα, hβ]; exact h11 p')
  by_cases a₀₁ : G₀₁
  · have hα (p : S) := affine_gate_linear_part _ _ _ _ a₀₁ (h01 p)
    choose αcode hαcode using hα
    by_cases a₁₀ : G₁₀
    · have hβ (p : S) := affine_gate_linear_part _ _ _ _ a₁₀ (h10 p)
      choose βcode hβcode using hβ
      by_cases a₁₁ : G₁₁
      · apply card_le_eight_of_binary_injection (fun (p : S) => (a p, αcode p, βcode p))
        intro p p' h
        have hα' : α p = α p' := by rw [hαcode p, hαcode p', show αcode p = αcode p' from congrArg (fun u => u.2.1) h]
        have hβ' : β p = β p' := by rw [hβcode p, hβcode p', show βcode p = βcode p' from congrArg (fun u => u.2.2) h]
        exact extS (congrArg Prod.fst h) (const₀₁ a₀₁ hα') (const₁₀ a₁₀ hβ')
          (const₁₁ a₁₁ hα' hβ') hα' hβ'
      · obtain ⟨hm, _⟩ := affine_gate_absent a₁₁
        have hαβ (p : S) : α p = β p := by
          apply LinearMap.ext
          intro u
          apply eq_of_binary_add_zero
          have h₀ := mul_eval_eq_of_smul
            (show ∃ b, α p = b • l₀ from ⟨αcode p, by simpa only [hm, add_zero] using hαcode p⟩) u
          have h₁ := mul_eval_eq_of_smul
            (show ∃ b, β p = b • l₁ from ⟨βcode p, by simpa only [hm, add_zero] using hβcode p⟩) u
          simpa only [h₀, h₁] using h00 p u
        apply card_le_eight_of_binary_injection (fun (p : S) => (a p, z p, αcode p))
        intro p p' h
        have hα' : α p = α p' := by rw [hαcode p, hαcode p', show αcode p = αcode p' from congrArg (fun u => u.2.2) h]
        have hβ' : β p = β p' := by rw [← hαβ p, ← hαβ p', hα']
        exact extS (congrArg Prod.fst h) (const₀₁ a₀₁ hα') (const₁₀ a₁₀ hβ')
          (congrArg (fun u => u.2.1) h) hα' hβ'
    · have a₁₁ : G₁₁ := Classical.byContradiction fun h => second_or_diagonal a₁₀ h
      obtain ⟨h₁, _⟩ := absent₁₀ a₁₀
      have hβz (p : S) : β p = 0 := by
        apply first_linear_part_zero (l := l₀) (m := m)
        · exact ⟨αcode p, hαcode p⟩
        · rw [add_comm]
          exact affine_gate_linear_part _ _ _ _ a₁₁ (h11 p)
        · intro u
          rw [← h₁, add_comm]
          exact h00 p u
      apply card_le_eight_of_binary_injection (fun (p : S) => (a p, s p, αcode p))
      intro p p' h
      have hα' : α p = α p' := by rw [hαcode p, hαcode p', show αcode p = αcode p' from congrArg (fun u => u.2.2) h]
      have hβ' := (hβz p).trans (hβz p').symm
      exact extS (congrArg Prod.fst h) (const₀₁ a₀₁ hα') (congrArg (fun u => u.2.1) h)
        (const₁₁ a₁₁ hα' hβ') hα' hβ'
  · have a₁₀ : G₁₀ := Classical.byContradiction fun h => both_axes_present a₀₁ h
    have a₁₁ : G₁₁ := Classical.byContradiction fun h => first_or_diagonal a₀₁ h
    obtain ⟨h₀, _⟩ := absent₀₁ a₀₁
    have hβ (p : S) := affine_gate_linear_part _ _ _ _ a₁₀ (h10 p)
    choose βcode hβcode using hβ
    have hαz (p : S) : α p = 0 := by
      apply first_linear_part_zero (l := l₁) (m := m)
      · exact ⟨βcode p, hβcode p⟩
      · exact affine_gate_linear_part _ _ _ _ a₁₁ (h11 p)
      · intro u
        rw [← h₀]
        exact h00 p u
    apply card_le_eight_of_binary_injection (fun (p : S) => (a p, b p, βcode p))
    intro p p' h
    have hα' := (hαz p).trans (hαz p').symm
    have hβ' : β p = β p' := by rw [hβcode p, hβcode p', show βcode p = βcode p' from congrArg (fun u => u.2.2) h]
    exact extS (congrArg Prod.fst h) (congrArg (fun u => u.2.1) h) (const₁₀ a₁₀ hβ')
      (const₁₁ a₁₁ hα' hβ') hα' hβ'

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_twoVisibleSquareAnnihilator_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_twoVisibleSquareAnnihilator_le_eight
