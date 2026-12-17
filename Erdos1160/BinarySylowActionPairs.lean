module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.PrimePowerSylowAutBound

/-!
# Pairs of automorphisms in a common binary Sylow subgroup
-/

@[expose] public section

namespace Erdos1160

local instance binarySylowActionPairsPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Pairs lying in a common Sylow two subgroup are bounded by the group
order multiplied by the order of one Sylow subgroup. -/
theorem card_pairs_in_common_sylow_two_le {A : Type*} [Group A] [Finite A]
    (R : Sylow 2 A) :
    Nat.card {a : Fin 2 → A // ∃ S : Sylow 2 A, ∀ i, a i ∈ S.toSubgroup} ≤
      Nat.card A * Nat.card R := by
  classical
  let X := {a : Fin 2 → A // ∃ S : Sylow 2 A, ∀ i, a i ∈ S.toSubgroup}
  let encode (a : X) : Σ S : Sylow 2 A, Fin 2 → S :=
    ⟨a.property.choose, fun i => ⟨a.val i, a.property.choose_spec i⟩⟩
  have hinj : Function.Injective encode := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun y : Σ S : Sylow 2 A, Fin 2 → S => fun i => (y.2 i : A)) he
  have hcard (S : Sylow 2 A) : Nat.card S = Nat.card R :=
    S.card_eq_multiplicity.trans R.card_eq_multiplicity.symm
  have hcount := Nat.le_of_dvd
    (Nat.pos_of_ne_zero R.toSubgroup.index_ne_zero_of_finite) R.card_dvd_index
  let : Fintype (Sylow 2 A) := Fintype.ofFinite _
  calc
    Nat.card X ≤ Nat.card (Σ S : Sylow 2 A, Fin 2 → S) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ S : Sylow 2 A, Nat.card (Fin 2 → S) := Nat.card_sigma
    _ = ∑ _ : Sylow 2 A, Nat.card R ^ 2 := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Nat.card_fun, Nat.card_fin]
      exact congrArg (fun n : ℕ => n ^ 2) (hcard S)
    _ = Nat.card R ^ 2 * Nat.card (Sylow 2 A) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, mul_comm]
      rfl
    _ ≤ Nat.card R ^ 2 * R.index := Nat.mul_le_mul_left _ hcount
    _ = Nat.card A * Nat.card R := by
      rw [pow_two, mul_assoc, R.card_mul_index, mul_comm]

/-- Combining an odd action cover with a pair in a common binary Sylow
subgroup costs at most one full automorphism and one binary one per pair. -/
theorem card_odd_action_and_binary_sylow_pairs_le
    {N H : Type} [Group N] [Finite N] [Group H] [Finite H]
    {r : ℕ} (hN : Nat.card N = 2 ^ r)
    (B : (H →* MulAut N) → Prop) (hB : Nat.card {b // B b} ≤ 2 ^ (4 * r + 3)) :
    Nat.card {a : (H →* MulAut N) × (Fin 2 → MulAut N) // B a.1 ∧
      ∃ S : Sylow 2 (MulAut N), ∀ i, a.2 i ∈ S.toSubgroup} ≤
      2 ^ (r * r + r.choose 2 + 4 * r + 3) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let R : Sylow 2 (MulAut N) := default
  let Y := {a : Fin 2 → MulAut N // ∃ S : Sylow 2 (MulAut N), ∀ i, a i ∈ S.toSubgroup}
  let X := {a : (H →* MulAut N) × (Fin 2 → MulAut N) // B a.1 ∧
    ∃ S : Sylow 2 (MulAut N), ∀ i, a.2 i ∈ S.toSubgroup}
  let e : X ≃ {b // B b} × Y :=
    { toFun := fun a => (⟨a.val.1, a.property.1⟩, ⟨a.val.2, a.property.2⟩)
      invFun := fun a => ⟨(a.1.val, a.2.val), a.1.property, a.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hAut := card_mulAut_le_of_card_two_pow N hN
  rw [← pow_mul] at hAut
  have hR := card_sylow_mulAut_prime_pow_le_choose_two hN R
  calc
    Nat.card X = Nat.card {b // B b} * Nat.card Y := by rw [Nat.card_congr e, Nat.card_prod]
    _ ≤ 2 ^ (4 * r + 3) * (Nat.card (MulAut N) * Nat.card R) :=
      Nat.mul_le_mul hB (card_pairs_in_common_sylow_two_le R)
    _ ≤ 2 ^ (4 * r + 3) * (2 ^ (r * r) * 2 ^ r.choose 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hAut hR)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

end Erdos1160

/-- info: 'Erdos1160.card_odd_action_and_binary_sylow_pairs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_odd_action_and_binary_sylow_pairs_le
