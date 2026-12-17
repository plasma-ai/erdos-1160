module

public import Erdos1160.OrderFiveExtensionChart
public import Mathlib.GroupTheory.Sylow

import Mathlib.Tactic.Group

/-!
# Counting the order-five extension charts

Conjugate the rotation action into a fixed Sylow subgroup of the
automorphism group. For each rotation action and conjugation exponent,
the complement actions lie in one centralizer coset, and the complement
power lies in the rotation's fixed subgroup.
-/

@[expose] public section

namespace Erdos1160

namespace OrderFiveExtensionChart

variable {N E : Type*} [Group N] [Finite N] [Group E] {d : ℕ}

private theorem exists_sylow_rotationAction (c : OrderFiveExtensionChart N E d)
    (R : Sylow 5 (MulAut N)) :
    ∃ c' : OrderFiveExtensionChart N E d, c'.rotationAction ∈ (R : Subgroup (MulAut N)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let A := Subgroup.zpowers c.rotationAction
  have hA : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, c.order_rotationAction, pow_one])
  obtain ⟨S, hS⟩ := hA.exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut N) S R
  refine ⟨c.changeKernel a⁻¹, ?_⟩
  have he : (c.changeKernel a⁻¹).rotationAction = MulAut.conj a c.rotationAction := by
    ext x
    simp only [changeKernel, MulEquiv.trans_apply, MulAut.inv_apply, MulAut.inv_symm,
      MulAut.conj_apply, MulAut.mul_apply]
  rw [he, ← ha]
  change MulAut.conj a c.rotationAction ∈ ((a • S : Sylow 5 (MulAut N)) : Set (MulAut N))
  rw [Sylow.coe_smul]
  exact Set.smul_mem_smul_set (hS (Subgroup.mem_zpowers _))

private theorem card_conjugators_le_card_centralizer {G : Type*} [Group G] [Finite G]
    (x y : G) :
    Nat.card {a : G // a * x * a⁻¹ = y} ≤ Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  classical
  by_cases h : Nonempty {a : G // a * x * a⁻¹ = y}
  · let b := Classical.choice h
    let encode (a : {a : G // a * x * a⁻¹ = y}) : Subgroup.centralizer ({x} : Set G) :=
      ⟨b.val⁻¹ * a.val, Subgroup.mem_centralizer_singleton_iff.mpr
        (mul_inv_eq_iff_eq_mul.mp (show (b.val⁻¹ * a.val) * x * (b.val⁻¹ * a.val)⁻¹ = x from calc
          _ = b.val⁻¹ * (a.val * x * a.val⁻¹) * b.val := by group
          _ = b.val⁻¹ * (b.val * x * b.val⁻¹) * b.val := by rw [a.property, b.property]
          _ = _ := by group))⟩
    exact Nat.card_le_card_of_injective encode fun a b h =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  · let : IsEmpty {a : G // a * x * a⁻¹ = y} := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- A uniform centralizer and fixed subgroup budget counts the marked
charts over a fixed kernel. -/
theorem gWith_orderFiveExtensionChart_le (N : Type) [Group N] [Finite N]
    {d n B C : ℕ} (hd : 0 < d) (R : Sylow 5 (MulAut N))
    (hC : ∀ a : MulAut N, orderOf a = 5 →
      Nat.card (Subgroup.centralizer ({a} : Set (MulAut N))) ≤ C)
    (hB : ∀ a : MulAut N, orderOf a = 5 → Nat.card {x : N // a x = x} ≤ B) :
    gWith (fun E => Nonempty (OrderFiveExtensionChart N E d)) n ≤ Nat.card R * (5 * (C * B)) := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let A := {a : R // orderOf (a : MulAut N) = 5}
  let J (a : A × Fin 5) := {x : MulAut N // x * (a.1.val : MulAut N) * x⁻¹ = (a.1.val : MulAut N) ^ a.2.val}
  let F (a : A) := {x : N // (a.val : MulAut N) x = x}
  let X := classesWith (fun E => Nonempty (OrderFiveExtensionChart N E d)) n
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (c : OrderFiveExtensionChart N E d),
      cls E = x.val ∧ c.rotationAction ∈ (R : Subgroup (MulAut N)) := by
    obtain ⟨E, ⟨_, ⟨c⟩⟩, hE⟩ := x.property
    obtain ⟨c, hc⟩ := c.exists_sylow_rotationAction R
    exact ⟨E, c, hE, hc⟩
  let E (x : X) := (hrep x).choose
  let c (x : X) : OrderFiveExtensionChart N (E x) d := (hrep x).choose_spec.choose
  let a (x : X) : A := ⟨⟨(c x).rotationAction, (hrep x).choose_spec.choose_spec.2⟩,
    (c x).order_rotationAction⟩
  let code (x : X) : Σ a : A × Fin 5, J a × F a.1 :=
    ⟨(a x, (c x).exponent), ⟨(c x).complementAction, (c x).action_conjugation hd⟩,
      ⟨(c x).defect, (c x).rotationAction_defect hd⟩⟩
  have hinj : Function.Injective code := by
    intro x y h
    have he := (c x).mulEquiv_of_same_data (c y) hd
      (congrArg (fun t : Σ a : A × Fin 5, J a × F a.1 => (t.1.1.val : MulAut N)) h)
      (congrArg (fun t : Σ a : A × Fin 5, J a × F a.1 => t.2.1.val) h)
      (congrArg (fun t : Σ a : A × Fin 5, J a × F a.1 => t.1.2) h)
      (congrArg (fun t : Σ a : A × Fin 5, J a × F a.1 => t.2.2.val) h)
    apply Subtype.ext
    exact (hrep x).choose_spec.choose_spec.1.symm.trans
      (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.choose_spec.1)
  let : Finite X := classesWith_finite _ _
  let : Fintype (A × Fin 5) := Fintype.ofFinite _
  have hA : Nat.card A ≤ Nat.card R := Nat.card_le_card_of_injective _ Subtype.val_injective
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ a : A × Fin 5, J a × F a.1) := Nat.card_le_card_of_injective code hinj
    _ = ∑ a : A × Fin 5, Nat.card (J a × F a.1) := Nat.card_sigma
    _ ≤ ∑ _ : A × Fin 5, C * B := Finset.sum_le_sum fun a _ => by
      rw [Nat.card_prod]
      exact Nat.mul_le_mul ((card_conjugators_le_card_centralizer _ _).trans
        (hC _ a.1.property)) (hB _ a.1.property)
    _ = Nat.card A * (5 * (C * B)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card,
        Nat.card_prod, Nat.card_fin]
      exact Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ hA

end OrderFiveExtensionChart

end Erdos1160
