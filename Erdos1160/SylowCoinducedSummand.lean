module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

/-! # A fixed Sylow restriction gives a common ambient representation -/

@[expose] public section

open Finset Representation

namespace Erdos1160

/-- Every extension of a fixed binary representation is a split summand of one common coinduced module. -/
theorem exists_split_coinduced_restriction {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module (ZMod 2) V] (P : Subgroup G) (ho : Odd P.index)
    (σ : Representation (ZMod 2) P V) (ρ : Representation (ZMod 2) G V) (hres : ρ.comp P.subtype = σ) :
    ∃ (i : ρ.asModule →ₗ[MonoidAlgebra (ZMod 2) G] (coind P.subtype σ).asModule)
      (r : (coind P.subtype σ).asModule →ₗ[MonoidAlgebra (ZMod 2) G] ρ.asModule), r.comp i = LinearMap.id := by
  classical
  subst σ
  let σ := ρ.comp P.subtype
  let W := coindV P.subtype σ
  let γ := coind P.subtype σ
  let := Fintype.ofFinite (G ⧸ P)
  let I : ρ.IntertwiningMap γ := {
    toFun := fun v => ⟨fun g => ρ g v, fun p g => by simp [σ, map_mul]⟩
    map_add' := by intro v w; ext g; exact (ρ g).map_add v w
    map_smul' := by intro c v; ext g; exact (ρ g).map_smul c v
    isIntertwining' := by intro g; ext v x; exact Eq.symm (by change ρ (x * g) v = _; rw [map_mul]; rfl) }
  have hcancel (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
    change (ρ g * ρ g⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  let f (w : W) (x : G ⧸ P) := ρ x.out (w.1 x.out⁻¹)
  have hmk (w : W) (g : G) : f w (QuotientGroup.mk g) = ρ g (w.1 g⁻¹) := by
    obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul P g
    dsimp [f]
    rw [hp, mul_inv_rev, map_mul]
    have he := w.2 p⁻¹ g⁻¹
    change w.1 ((p : G)⁻¹ * g⁻¹) = ρ (p : G)⁻¹ (w.1 g⁻¹) at he
    rw [he]
    change ρ g (ρ p (ρ (p : G)⁻¹ (w.1 g⁻¹))) = _
    rw [hcancel]
  have heq (g : G) (w : W) (x : G ⧸ P) : f ((γ g) w) (g • x) = ρ g (f w x) := by
    induction x using QuotientGroup.induction_on with | H x =>
      change f ((γ g) w) (QuotientGroup.mk (g * x)) = _
      rw [hmk, hmk, map_mul]
      change (ρ g) (ρ x (w.1 ((g * x)⁻¹ * g))) = _
      rw [mul_inv_rev, inv_mul_cancel_right]
  let R : γ.IntertwiningMap ρ := {
    toFun := fun w => ∑ x : G ⧸ P, f w x
    map_add' := by intro v w; simp [f, sum_add_distrib]
    map_smul' := by intro c v; simp [f, smul_sum]
    isIntertwining' := by
      intro g
      ext w
      change ∑ x : G ⧸ P, f ((γ g) w) x = ρ g (∑ x : G ⧸ P, f w x)
      rw [map_sum]
      exact ((Equiv.sum_comp (MulAction.toPerm g) (f ((γ g) w))).symm).trans (sum_congr rfl (fun x _ => heq g w x)) }
  have hsplit (v : V) : ∑ x : G ⧸ P, f (I v) x = v := by
    have hv (x : G ⧸ P) : f (I v) x = v := hcancel x.out v
    simp_rw [hv]
    rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, ← P.index_eq_card,
      ← Nat.cast_smul_eq_nsmul (R := ZMod 2), ho.natCast_zmod_two, one_smul]
  refine ⟨IntertwiningMap.equivLinearMapAsModule _ _ I, IntertwiningMap.equivLinearMapAsModule _ _ R, ?_⟩
  ext v
  exact hsplit (ρ.asModuleEquiv v)

end Erdos1160
