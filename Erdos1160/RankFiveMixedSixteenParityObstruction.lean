module

public import Erdos1160.RankFiveMixedSixteenInversionCount
import Erdos1160.ElementaryFrattiniSquareAction
import Erdos1160.SingleActiveExtension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# A parity obstruction for the mixed Frattini kernel of order sixteen

An action that fixes the elementary summand pointwise can only move it
by adding the parity of the order-four coordinate times a fixed vector.
If every action has this form, nonzero shifts cannot occur.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

private theorem square_lift_swap {N E Q : Type*} [Group N] [Group E] [CommGroup Q]
    (S : GroupExtension N E Q) (x y : E) :
    ∃ b : N, y * x = S.inl b * (x * y) := by
  have hk : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

/-- The deviation of a square coefficient is in the norm image of the
action of the lift being squared. -/
theorem extension_square_norm_deviation {N E Q : Type*}
    [CommGroup N] [Group E] [CommGroup Q] (S : GroupExtension N E Q)
    (x y : E) (s : N) (hs : x ^ 2 = S.inl s) :
    ∃ b : N, S.conjAct y s * s⁻¹ = b * S.conjAct x b := by
  obtain ⟨b, hb⟩ := square_lift_swap S x y
  have hyx : MulAut.conj y x = S.inl b * x := by
    change y * x * y⁻¹ = S.inl b * x
    rw [hb]
    group
  have hys : MulAut.conj y (x ^ 2) = S.inl (S.conjAct y s) := by
    rw [hs, S.inl_conjAct_comm]
    rfl
  have hm : S.inl (S.conjAct x b) * x = x * S.inl b := by
    rw [S.inl_conjAct_comm]
    group
  have hbs : (S.inl b * x) ^ 2 = S.inl (b * S.conjAct x b) * x ^ 2 := by
    calc
      _ = S.inl b * ((x * S.inl b) * x) := by rw [pow_two]; group
      _ = S.inl b * ((S.inl (S.conjAct x b) * x) * x) := by rw [hm]
      _ = _ := by rw [map_mul, pow_two]; group
  have h := map_pow (MulAut.conj y) x 2
  rw [hys, hyx, hbs, hs, ← map_mul] at h
  have he := S.inl_injective h
  exact ⟨b, by rw [he, mul_inv_cancel_right]⟩

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₅" => RankFiveInversionBinaryQuotient

local instance rankFiveParityObstructionFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance rankFiveParityObstructionDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

private def parityHom : N₁₆ →* Multiplicative (ZMod 2) :=
  ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.comp
    (AddMonoidHom.fst (ZMod 4) (Fin 2 → ZMod 2))).toMultiplicative

private theorem parity_squares_iff :
    ∀ a : N₁₆, a ^ 2 = 1 ↔ inversionSixteenParity a = 0 := by
  decide +kernel

private theorem automorphism_preserves_parity (u : MulAut N₁₆) (a : N₁₆) :
    parityHom (u a) = parityHom a := by
  apply Multiplicative.toAdd.injective
  change inversionSixteenParity (u a) = inversionSixteenParity a
  have he : inversionSixteenParity (u a) = 0 ↔ inversionSixteenParity a = 0 := by
    rw [← parity_squares_iff, ← parity_squares_iff, ← map_pow]
    simpa only [map_one] using (u.injective.eq_iff : u (a ^ 2) = u 1 ↔ a ^ 2 = 1)
  exact (by decide +kernel : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y) _ _ he

private theorem lift_square_exists {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅) (x : P) :
    ∃ a : N₁₆, x ^ 2 = S.inl a := by
  have hm : x ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x ^ 2) = 1
    rw [map_pow, rankFiveInversionBinaryQuotient_square]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hm)
  exact ⟨a, ha.symm⟩

/-- An extension with this Frattini kernel has a lift whose square has odd
order-four coordinate. -/
theorem mixed_sixteen_frattini_exists_odd_square {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (S : GroupExtension N₁₆ P Q₅) (hΦ : S.inl.range = frattini P) :
    ∃ (x : P) (a : N₁₆), x ^ 2 = S.inl a ∧ inversionSixteenParity a = 1 := by
  by_contra! h
  let K := parityHom.ker.map S.inl
  let : K.Normal := ⟨fun _ hb y => by
    obtain ⟨b, hb, rfl⟩ := hb
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    change parityHom b = 1 at hb
    change parityHom (S.conjAct y b) = 1
    exact (automorphism_preserves_parity (S.conjAct y) b).trans hb⟩
  have hs (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := lift_square_exists S y
    rw [ha]
    apply Subgroup.mem_map_of_mem
    have hp := (by decide +kernel : ∀ p : ZMod 2, p ≠ 1 → p = 0) _ (h y a ha)
    exact MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd hp)
  have hincl := frattini_le_normal_of_squares_mem hP K hs
  rw [← hΦ] at hincl
  let a : N₁₆ := Multiplicative.ofAdd (1, 0)
  obtain ⟨b, hb, hba⟩ := hincl (show S.inl a ∈ S.inl.range from ⟨a, rfl⟩)
  exact (by decide +kernel : parityHom a ≠ 1) (S.inl_injective hba ▸ MonoidHom.mem_ker.mp hb)

/-- When every action restricts to the identity on the elementary summand,
no action can add an order-four parity shift to that summand. -/
theorem mixed_sixteen_frattini_parity_shift_eq_zero {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (S : GroupExtension N₁₆ P Q₅) (hΦ : S.inl.range = frattini P)
    (c : P → (Fin 2 → ZMod 2))
    (hact : ∀ x : P, ∀ a : N₁₆,
      (S.conjAct x a).toAdd.2 = a.toAdd.2 + inversionSixteenParity a • c x) :
    ∀ x, c x = 0 := by
  obtain ⟨y, a, ha, hp⟩ := mixed_sixteen_frattini_exists_odd_square hP S hΦ
  have hfix := congrArg (fun d : N₁₆ => d.toAdd.2) (fixed_square_of_active_lift S y a ha)
  rw [hact, hp, one_smul] at hfix
  have hcy : c y = 0 := add_left_cancel (hfix.trans (add_zero _).symm)
  intro x
  obtain ⟨b, hb⟩ := extension_square_norm_deviation S y x a ha
  have hw := congrArg (fun z : N₁₆ => z.toAdd.2) hb
  change (S.conjAct x a).toAdd.2 + (-a.toAdd.2) = b.toAdd.2 + (S.conjAct y b).toAdd.2 at hw
  rw [hact, hact, hp, one_smul, hcy, smul_zero, add_zero] at hw
  have hz : b.toAdd.2 + b.toAdd.2 = (0 : Fin 2 → ZMod 2) := by
    funext i
    exact CharTwo.add_self_eq_zero (b.toAdd.2 i)
  have hm : a.toAdd.2 + c x + -a.toAdd.2 = c x := by abel
  exact hm.symm.trans (hw.trans hz)

end Erdos1160

/-- info: 'Erdos1160.mixed_sixteen_frattini_parity_shift_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_sixteen_frattini_parity_shift_eq_zero
