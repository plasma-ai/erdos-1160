module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Lifting a prescribed Sylow restriction across an abelian kernel -/

@[expose] public section

open Finset
open scoped IsMulCommutative

namespace Erdos1160

private theorem cocycle_on_cosets_injective {G A : Type*} [Group G] [CommGroup A] [Finite G]
    (P : Subgroup G) (α : G →* MulAut A) (hcop : (Nat.card A).Coprime P.index) :
    ∃ t : {c : G → A // (∀ g x, c (g * x) = c g * α g (c x)) ∧ (∀ p : P, c p = 1)} → A,
      Function.Injective t := by
  classical
  let X := {c : G → A // (∀ g x, c (g * x) = c g * α g (c x)) ∧ (∀ p : P, c p = 1)}
  let := Fintype.ofFinite (G ⧸ P)
  let f (c : X) (x : G ⧸ P) := c.1 x.out
  have hmk (c : X) (g : G) : f c (QuotientGroup.mk g) = c.1 g := by
    obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul P g
    dsimp [f]
    rw [hp, c.2.1, c.2.2 p, map_one, mul_one]
  let t (c : X) := ∏ x : G ⧸ P, f c x
  refine ⟨t, ?_⟩
  have hgt (c : X) (g : G) : t c = c.1 g ^ P.index * α g (t c) := by
    have hf (x : G ⧸ P) : f c (g • x) = c.1 g * α g (f c x) := by
      induction x using QuotientGroup.induction_on with | H x =>
        change f c (QuotientGroup.mk (g * x)) = _
        rw [hmk, hmk, c.2.1]
    calc
      _ = ∏ x : G ⧸ P, f c (g • x) := (Equiv.prod_comp (MulAction.toPerm g) (f c)).symm
      _ = ∏ x : G ⧸ P, (c.1 g * α g (f c x)) := prod_congr rfl (fun x _ => hf x)
      _ = _ := by simp [t, prod_mul_distrib, map_prod, P.index_eq_card, Nat.card_eq_fintype_card]
  intro c d ht
  apply Subtype.ext
  funext g
  apply (powCoprime hcop).injective
  change c.1 g ^ P.index = d.1 g ^ P.index
  exact mul_right_cancel ((hgt c g).symm.trans (ht.trans (by rw [hgt d g, ht])))

/-- Prescribing both the subgroup restriction and the quotient action costs at most the abelian kernel order. -/
theorem card_hom_fixed_restriction_and_composite_le {G B C : Type*} [Group G] [Finite G] [Group B] [Group C]
    (P : Subgroup G) (π : B →* C) [IsMulCommutative π.ker] [Finite π.ker]
    (hcop : (Nat.card π.ker).Coprime P.index) (ρ : P →* B) (τ : G →* C) :
    Nat.card {φ : G →* B // φ.comp P.subtype = ρ ∧ π.comp φ = τ} ≤ Nat.card π.ker := by
  classical
  let X := {φ : G →* B // φ.comp P.subtype = ρ ∧ π.comp φ = τ}
  by_cases hx : Nonempty X
  · let ψ := hx.some
    let α : G →* MulAut π.ker := MulAut.conjNormal.comp ψ.1
    let c (φ : X) (g : G) : π.ker := ⟨φ.1 g * (ψ.1 g)⁻¹, by
      change π (φ.1 g * (ψ.1 g)⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact DFunLike.congr_fun (φ.2.2.trans ψ.2.2.symm) g⟩
    have hm (φ : X) (g x : G) : c φ (g * x) = c φ g * α g (c φ x) := by
      apply Subtype.ext
      change φ.1 (g * x) * (ψ.1 (g * x))⁻¹ = _ * (ψ.1 g * _ * (ψ.1 g)⁻¹)
      simp [c, map_mul, mul_assoc]
    have hP (φ : X) (p : P) : c φ p = 1 := by
      apply Subtype.ext
      change φ.1 p * (ψ.1 p)⁻¹ = 1
      exact mul_inv_eq_one.mpr (DFunLike.congr_fun (φ.2.1.trans ψ.2.1.symm) p)
    obtain ⟨t, ht⟩ := cocycle_on_cosets_injective P α hcop
    let F (φ : X) := t ⟨c φ, hm φ, hP φ⟩
    apply Nat.card_le_card_of_injective F
    intro φ χ h
    have he := congrArg Subtype.val (ht h)
    apply Subtype.ext
    ext g
    exact mul_right_cancel (congrArg Subtype.val (congrFun he g))
  · let : IsEmpty X := not_nonempty_iff.mp hx
    change Nat.card X ≤ _
    simp

end Erdos1160
