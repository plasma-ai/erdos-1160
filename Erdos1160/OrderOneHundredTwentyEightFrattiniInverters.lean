module

public import Erdos1160.OrderSixtyFourFrattiniInverters

/-!
# Reflections on dihedral kernels of order 128

The fixed point count enters the bound together with the number of
inverters. This keeps the joint bound small when the rotation moves six
directions.
-/

@[expose] public section

namespace Erdos1160

private def movingInverterCap (m : ℕ) : ℕ :=
  if m = 2 then 3 else if m = 4 then 30 else 1395

private def inverterKernelCap (r d m s : ℕ) : ℕ :=
  if m = 6 then 1 else s ^ d * (2 ^ (7 - r)) ^ (m / 2)

/-- Bounds on the joint number of reflections and fixed elements per rotation. -/
def order128JointInverterCap (r : ℕ) : ℕ :=
  if r = 2 then 768 else if r = 3 then 1536 else if r = 4 then 15360 else
  if r = 5 then 16128 else if r = 6 then 23040 else if r = 7 then 40320 else 0

set_option maxRecDepth 10000 in
private theorem jointInverterCap_arithmetic :
    ∀ (r : Fin 8) (d : Fin 4) (m : Fin 8) (s : Fin 9),
      r.val = d.val + m.val → (m.val = 2 ∨ m.val = 4 ∨ m.val = 6) →
      s.val ≤ 2 ^ (7 - r.val) → s.val * 2 ^ d.val ≤ 8 →
      (Higman.glCard d.val * movingInverterCap m.val *
        inverterKernelCap r.val d.val m.val s.val) * (s.val * 2 ^ d.val) ≤
        order128JointInverterCap r.val := by
  intro r
  fin_cases r <;> decide +kernel

/-- Rank-specific joint bounds for the reflections and squares at order 768. -/
theorem card_order128_joint_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 128) (a : MulAut N)
    (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 8) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤
      order128JointInverterCap (Group.rank N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 7) hN
  have hu : u ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change f a ^ 3 = 1
    rw [← map_pow, hpow, map_one]
  have hune : u ≠ 1 := frattini_order_three_ne_one hp a ha
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    change (binaryMulAutLinearEquiv V (MulAut.congr e u)) ^ 3 = 1
    rw [← map_pow, ← map_pow, hu, map_one, map_one]
  have hαne : α ≠ 1 := by
    intro h
    apply hune
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  have hdim : Module.finrank (ZMod 2) V = Group.rank N := by
    simp [V, Module.finrank_fintype_fun_eq_card]
  obtain ⟨hr, hΦ⟩ := card_frattini_of_two_pow_card (n := 7) hN
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hfcl := (card_frattini_fixed_le hp a ha).trans hF
  change Nat.card {x : Q // u x = x} ≤ 8 at hfcl
  have hfd : d ≤ 3 := by
    rw [hfcpow] at hfcl
    by_contra! h
    have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ d by omega)
    omega
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow] at hprod
  have hsprod : s * 2 ^ d ≤ 8 := hprod.symm.trans_le hF
  have hsplit := ternaryFixed_finrank_add_moving α hα
  rw [hdim] at hsplit
  change d + Module.finrank (ZMod 2) (ternaryMoving α) = Group.rank N at hsplit
  let m := Module.finrank (ZMod 2) (ternaryMoving α)
  change d + m = Group.rank N at hsplit
  have hmov := ternary_moving_finrank_eq_two_or_four_or_six_of_rank_at_most_seven α hα hαne (hdim.symm ▸ hr)
  change m = 2 ∨ m = 4 ∨ m = 6 at hmov
  have hLift {k : ℕ} (hk : k = 1 ∨ k = 2)
      (hm : Module.finrank (ZMod 2) (ternaryMoving α) = 2 * k) :
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
        s ^ d * (2 ^ (7 - Group.rank N)) ^ k := by
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_generators hp a ha e hk hm
    have hc := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin, hΦ] at hc
    exact hc
  have hInv :
      Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * u = u⁻¹ * b} = Nat.card (BinaryInverters α) := by
    rw [← card_binary_mulAut_inverters_eq A]
    apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
    intro b
    change (b ^ 2 = 1 ∧ b * u = u⁻¹ * b) ↔
      (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e u =
        (MulAut.congr e u)⁻¹ * MulAut.congr e b)
    simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul,
      (MulAut.congr e).injective.eq_iff]
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  have hcube := ternaryMovingRotation_cube α hα
  have hfree := ternaryMovingRotation_free α hα
  let : Module.Finite (ZMod 2) (ternaryMoving α) := Module.Finite.of_finite
  have hmoving : Nat.card (BinaryInverters (ternaryMovingRotation α hα)) ≤
      movingInverterCap m := by
    rcases hmov with hm | hm | hm
    · rw [hm, show movingInverterCap 2 = 3 by decide]
      exact card_binary_inverters_le_three hcube hfree hm
    · rw [hm, show movingInverterCap 4 = 30 by decide]
      exact card_binary_inverters_le_thirty hcube hfree hm
        (five_le_card_invariant_binary_planes (ternaryMovingRotation α hα) hcube hfree hm)
    · rw [hm, show movingInverterCap 6 = 1395 by decide]
      exact card_binary_inverters_le_1395 hcube hfree hm
  have hk :
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
        inverterKernelCap (Group.rank N) d m s := by
    rcases hmov with hm | hm | hm
    · simpa [hm, inverterKernelCap] using
        hLift (Or.inl rfl : 1 = 1 ∨ 1 = 2) (show _ = 2 * 1 from hm)
    · simpa [hm, inverterKernelCap] using
        hLift (Or.inr rfl : 2 = 1 ∨ 2 = 2) (show _ = 2 * 2 from hm)
    · simp only [inverterKernelCap, hm, ↓reduceIte]
      rcases (show Group.rank N = 6 ∨ Group.rank N = 7 by omega) with h | h
      · have hd : d = 0 := by omega
        have hc : Nat.card {x : Q // u x = x} = 1 := by rw [hfcpow, hd, pow_zero]
        let : Subsingleton {x : Q // u x = x} := Finite.card_le_one_iff_subsingleton.mp hc.le
        apply card_frattini_kernel_centralizer_le_one_of_fixed_free a
          (by rw [hΦ, h]; decide)
        intro x hx
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : {x : Q // u x = x})
          ⟨1, map_one u⟩)
      · have hc := card_ker_frattiniQuotientMulAut_dvd N
        rw [hΦ, h, show 7 - 7 = 0 by decide, pow_zero, one_pow] at hc
        exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
          (Nat.le_of_dvd (by decide) hc)
  have hsΦ : s ≤ 2 ^ (7 - Group.rank N) := by
    rw [← hΦ]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hs : s ≤ 8 :=
    (Nat.le_mul_of_pos_right s (by positivity : 0 < 2 ^ d)).trans hsprod
  have hlinear := (card_binary_inverters_le_gl_mul_moving α hα).trans
    (Nat.mul_le_mul_left _ hmoving)
  have hbound := hb.trans (Nat.mul_le_mul hlinear hk)
  have harith := jointInverterCap_arithmetic ⟨Group.rank N, by omega⟩ ⟨d, by omega⟩
    ⟨m, by omega⟩ ⟨s, by omega⟩ hsplit.symm hmov hsΦ hsprod
  rw [hprod]
  exact (Nat.mul_le_mul_right (s * 2 ^ d) hbound).trans harith

end Erdos1160

/-- info: 'Erdos1160.card_order128_joint_inverters_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order128_joint_inverters_le
