module

public import Erdos1160.HigmanRankOneFiber
public import Erdos1160.HigmanCount
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The strict coefficient pairs on the basis vectors of the hyperplane, with
index zero reserved for the vector outside it. -/
abbrev RankOneHPair (d : ℕ) := {p : Idx d // p.val.1 < p.val.2 ∧ 0 < p.val.1.val}

private def rankOneHPairEquiv (d : ℕ) : RankOneHPair d ≃ Idx (d - 2) := by
  let downFirst (p : RankOneHPair d) : Fin (d - 2) := ⟨p.val.val.1.val - 1, by
    have h := p.property.1
    have h₁ := p.property.2
    have h₂ := p.val.val.2.isLt
    change p.val.val.1.val < p.val.val.2.val at h
    omega⟩
  let downSecond (p : RankOneHPair d) : Fin (d - 2) := ⟨p.val.val.2.val - 2, by
    have h := p.property.1
    have h₁ := p.property.2
    have h₂ := p.val.val.2.isLt
    change p.val.val.1.val < p.val.val.2.val at h
    omega⟩
  let upFirst (i : Fin (d - 2)) : Fin d := ⟨i.val + 1, by have := i.isLt; omega⟩
  let upSecond (i : Fin (d - 2)) : Fin d := ⟨i.val + 2, by have := i.isLt; omega⟩
  have hup (p : Idx (d - 2)) : upFirst p.val.1 < upSecond p.val.2 := by
    change p.val.1.val + 1 < p.val.2.val + 2
    have h : p.val.1.val ≤ p.val.2.val := p.property
    omega
  refine
    { toFun := fun p => ⟨(downFirst p, downSecond p), by
        change p.val.val.1.val - 1 ≤ p.val.val.2.val - 2
        have h : p.val.val.1.val < p.val.val.2.val := p.property.1
        have h' := p.property.2
        omega⟩
      invFun := fun p => ⟨⟨(upFirst p.val.1, upSecond p.val.2), (hup p).le⟩,
        hup p, Nat.succ_pos p.val.1.val⟩
      left_inv := fun p => ?_
      right_inv := fun p => ?_ }
  · apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change p.val.val.1.val - 1 + 1 = p.val.val.1.val
      have := p.property.2
      omega
    · change p.val.val.2.val - 2 + 2 = p.val.val.2.val
      have h : p.val.val.1.val < p.val.val.2.val := p.property.1
      have h' := p.property.2
      omega
  · apply Subtype.ext
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change p.val.1.val + 1 - 1 = p.val.1.val
      omega
    · change p.val.2.val + 2 - 2 = p.val.2.val
      omega

/-- There are exactly `(d-1).choose 2` strict pairs on the hyperplane basis. -/
theorem card_rankOneHPair (d : ℕ) : Fintype.card (RankOneHPair d) = (d - 1).choose 2 := by
  rw [Fintype.card_congr (rankOneHPairEquiv d), card_idx, Nat.choose_two_right]
  by_cases hd : 2 ≤ d
  · rw [show d - 2 + 1 = d - 1 by omega, show d - 1 - 1 = d - 2 by omega,
      Nat.mul_comm (d - 2) (d - 1)]
  · rw [show d - 2 = 0 by omega, show d - 1 = 0 by omega]

/-- A coefficient array whose strict hyperplane pairs lie in the prescribed joint
fibers. The squared entries and the pairs meeting index zero are unrestricted. -/
abbrev RankOneResidualChart {A : Type*} [AddCommGroup A] {d : ℕ}
    (Ω : AddSubgroup A) (σ : A →+ ZMod 2) (tau : Ω →+ ZMod 2)
    (value : RankOneHPair d → ZMod 2) :=
  {b : Idx d → A // ∀ p : RankOneHPair d, ∃ x : Ω,
    x.val = b p.val ∧ σ x.val = 0 ∧ tau x = value p}

/-- Each strict hyperplane pair removes two binary coefficients from the array. -/
theorem card_rankOneResidualChart_le {A : Type*} [AddCommGroup A] [Finite A] {d k : ℕ}
    (hk : 1 ≤ k) (hA : Nat.card A = 2 ^ (k + 1))
    (Ω : AddSubgroup A) (σ : A →+ ZMod 2) (hσ : Function.Surjective σ)
    (tau : Ω →+ ZMod 2) (z : Ω) (hzσ : σ z.val = 0) (hztau : tau z = 1)
    (value : RankOneHPair d → ZMod 2) :
    Nat.card (RankOneResidualChart Ω σ tau value) ≤
      2 ^ ((k + 1) * d * (d + 1) / 2 - 2 * (d - 1).choose 2) := by
  classical
  let S := RankOneHPair d
  let T := {p : Idx d // ¬ (p.val.1 < p.val.2 ∧ 0 < p.val.1.val)}
  let F (p : S) := {x : Ω // σ x.val = 0 ∧ tau x = value p}
  let e (b : RankOneResidualChart Ω σ tau value) : (∀ p : S, F p) × (T → A) :=
    (fun p => ⟨(b.property p).choose, (b.property p).choose_spec.2⟩, fun p => b.val p.val)
  have he : Function.Injective e := by
    intro b q h
    apply Subtype.ext
    funext p
    by_cases hp : p.val.1 < p.val.2 ∧ 0 < p.val.1.val
    · let s : S := ⟨p, hp⟩
      have h' := congrArg (fun a : (∀ p : S, F p) × (T → A) => (a.1 s).val.val) h
      exact (b.property s).choose_spec.1.symm.trans (h'.trans (q.property s).choose_spec.1)
    · exact congrArg (fun a : (∀ p : S, F p) × (T → A) => a.2 ⟨p, hp⟩) h
  have hF (p : S) : Nat.card (F p) ≤ 2 ^ (k - 1) := by
    have h := four_mul_card_rank_one_lift_fiber_le Ω σ hσ tau z hzσ hztau (value p)
    change 4 * Nat.card (F p) ≤ Nat.card A at h
    rw [hA, show k + 1 = k - 1 + 2 by omega, pow_add] at h
    change 4 * Nat.card (F p) ≤ 2 ^ (k - 1) * 4 at h
    omega
  have hcardS : Fintype.card S = (d - 1).choose 2 := card_rankOneHPair d
  have hcardT : Fintype.card T = Fintype.card (Idx d) - Fintype.card S :=
    Fintype.card_subtype_compl _
  have hsum : Fintype.card S + Fintype.card T = Fintype.card (Idx d) := by
    have hs : Fintype.card S ≤ Fintype.card (Idx d) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    omega
  have hcount : Nat.card (RankOneResidualChart Ω σ tau value) ≤
      2 ^ ((k - 1) * Fintype.card S + (k + 1) * Fintype.card T) := by
    calc
      _ ≤ Nat.card ((∀ p : S, F p) × (T → A)) := Nat.card_le_card_of_injective e he
      _ = (∏ p : S, Nat.card (F p)) * (2 ^ (k + 1)) ^ (Fintype.card T) := by
        rw [Nat.card_prod, Nat.card_pi, Nat.card_fun, hA, Nat.card_eq_fintype_card]
      _ ≤ (∏ _ : S, 2 ^ (k - 1)) * (2 ^ (k + 1)) ^ (Fintype.card T) :=
        Nat.mul_le_mul_right _ (Finset.prod_le_prod fun p _ => hF p)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_mul, ← pow_add]
  have hsumExp : (k - 1) * Fintype.card S + (k + 1) * Fintype.card T + 2 * Fintype.card S =
      (k + 1) * Fintype.card (Idx d) := by
    calc
      _ = (k - 1 + 2) * Fintype.card S + (k + 1) * Fintype.card T := by ring
      _ = (k + 1) * (Fintype.card S + Fintype.card T) := by
        rw [show k - 1 + 2 = k + 1 by omega]
        ring
      _ = _ := by rw [hsum]
  have htri : (k + 1) * Fintype.card (Idx d) ≤ (k + 1) * d * (d + 1) / 2 := by
    rw [card_idx]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (k + 1) (Nat.div_mul_le_self (d * (d + 1)) 2)
  apply hcount.trans (Nat.pow_le_pow_right (by decide) ?_)
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_rankOneResidualChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_rankOneResidualChart_le
