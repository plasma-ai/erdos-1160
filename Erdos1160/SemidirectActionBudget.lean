module

public import Erdos1160.FrattiniSylowTwo

/-!
# Counting a prescribed family of complement actions
-/

@[expose] public section

namespace Erdos1160

/-- For each allowed normal-factor action, a specified 2-subgroup of the
kernel automorphism group bounds the choices of complement generator actions. -/
theorem card_normal_and_complement_actions_le
    (N H I : Type) [Group N] [Finite N] [Group H] [Finite H] [Finite I] {n : ℕ}
    (hcard : Nat.card N = 2 ^ n) (A : (H →* MulAut N) → Prop)
    (R : (H →* MulAut N) → Subgroup (MulAut N)) (hR : ∀ f, IsPGroup 2 (R f)) :
    Nat.card {a : (H →* MulAut N) × (I → MulAut N) // A a.1 ∧ ∀ i, a.2 i ∈ R a.1} ≤
      Nat.card {f // A f} * 2 ^ (Nat.card I * (n ^ 2 / 2)) := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (H →* MulAut N) :=
    Finite.of_injective (fun f : H →* MulAut N => (f : H → MulAut N)) DFunLike.coe_injective
  let X := {a : (H →* MulAut N) × (I → MulAut N) // A a.1 ∧ ∀ i, a.2 i ∈ R a.1}
  let Y := {f // A f}
  let : Fintype Y := Fintype.ofFinite Y
  let code (a : X) : Σ f : Y, I → R f.val :=
    ⟨⟨a.val.1, a.property.1⟩, fun i => ⟨a.val.2 i, a.property.2 i⟩⟩
  have hinj : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    let forget (c : Σ f : Y, I → R f.val) : (H →* MulAut N) × (I → MulAut N) :=
      (c.1.val, fun i => (c.2 i).val)
    exact congrArg forget h
  have hcardR (f : Y) : Nat.card (R f.val) ≤ 2 ^ (n ^ 2 / 2) := by
    obtain ⟨S, hS⟩ := (hR f.val).exists_le_sylow
    exact (Nat.card_le_card_of_injective (Subgroup.inclusion hS) (Subgroup.inclusion_injective _)).trans
      (card_sylow_two_mulAut_le_of_card N hcard S)
  calc
    Nat.card X ≤ Nat.card (Σ f : Y, I → R f.val) := Nat.card_le_card_of_injective code hinj
    _ = ∑ f : Y, Nat.card (I → R f.val) := Nat.card_sigma
    _ ≤ ∑ _f : Y, 2 ^ (Nat.card I * (n ^ 2 / 2)) := by
      refine Finset.sum_le_sum fun f _ => ?_
      rw [Nat.card_fun, mul_comm (Nat.card I), pow_mul]
      exact Nat.pow_le_pow_left (hcardR f) _
    _ = Nat.card Y * 2 ^ (Nat.card I * (n ^ 2 / 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl

end Erdos1160

/-- info: 'Erdos1160.card_normal_and_complement_actions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_normal_and_complement_actions_le
