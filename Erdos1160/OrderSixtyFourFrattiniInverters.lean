module

public import Erdos1160.BinaryTernaryMovingSix
public import Erdos1160.BinaryTernaryRankSix
public import Erdos1160.OrderThirtyTwoFrattiniInverters
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.HigmanFixedSpaceStabilizer

/-!
# Involutive Frattini reflections on kernels of order 64

The rotation has at most four fixed points. Its fixed Frattini quotient
therefore has dimension at most two. The orbited generators and fixed lifts
bound the number of lifts of each linear inverter.
-/

@[expose] public section

namespace Erdos1160

private theorem ternaryFixed_map_of_inverter
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a b : V ≃ₗ[ZMod 2] V} (ha : a ^ 3 = 1) (hb : b * a = a⁻¹ * b)
    (x : ternaryFixed a) : b x ∈ ternaryFixed a := by
  have hx := (mem_ternaryFixed_iff a x).mp x.property
  have he : b (x : V) = a (a (b (x : V))) :=
    (congrArg b hx.symm).trans (inverter_apply ha hb x)
  exact (mem_ternaryFixed_iff a _).mpr
    ((congrArg a he).trans (ternary_cube_apply ha (b x)))

/-- A binary inverter is determined by its restrictions to the fixed and
moving spaces. -/
theorem card_binary_inverters_le_gl_mul_moving
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) :
    Nat.card (BinaryInverters a) ≤ Higman.glCard (Module.finrank (ZMod 2) (ternaryFixed a)) *
      Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
  let F := ternaryFixed a
  let M := ternaryMoving a
  let : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let : Finite (F ≃ₗ[ZMod 2] F) :=
    Finite.of_injective (fun e : F ≃ₗ[ZMod 2] F => (e : F → F)) DFunLike.coe_injective
  let : Finite (M ≃ₗ[ZMod 2] M) :=
    Finite.of_injective (fun e : M ≃ₗ[ZMod 2] M => (e : M → M)) DFunLike.coe_injective
  let encode (b : BinaryInverters a) : (F ≃ₗ[ZMod 2] F) ×
      BinaryInverters (ternaryMovingRotation a ha) :=
    (binaryRestrict F b.val (ternaryFixed_map_of_inverter ha b.property.2),
      ⟨ternaryMovingInverter a b.val ha b.property.2,
        ternaryMovingInverter_sq a b.val ha b.property.2 b.property.1,
        ternaryMovingInverter_mul_rotation a b.val ha b.property.2⟩)
  have hinj : Function.Injective encode := by
    intro b c h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have hx : x ∈ ternaryFixed a ⊔ ternaryMoving a := by
      rw [(ternaryFixed_isCompl_moving a ha).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hy' : b.val y = c.val y :=
      congrArg (fun p => ((p.1 ⟨y, hy⟩ : F) : V)) h
    have hz' : b.val z = c.val z :=
      congrArg (fun p => ((p.2.val ⟨z, hz⟩ : M) : V)) h
    rw [map_add, map_add, hy', hz']
  have hc := Nat.card_le_card_of_injective encode hinj
  rwa [Nat.card_prod, Higman.binaryLinearAut_card] at hc

/-- A two-dimensional fixed space adds at most six choices to the
moving-space inverter. -/
theorem card_binary_inverters_le_six_mul_moving
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hf : Module.finrank (ZMod 2) (ternaryFixed a) = 2) :
    Nat.card (BinaryInverters a) ≤ 6 * Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
  simpa only [hf, show Higman.glCard 2 = 6 by decide] using card_binary_inverters_le_gl_mul_moving a ha

/-- The Frattini subgroup order follows from the rank and order of the group. -/
theorem card_frattini_of_two_pow_card {N : Type*} [Group N] [Finite N]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) :
    Group.rank N ≤ n ∧ Nat.card (frattini N) = 2 ^ (n - Group.rank N) := by
  have hp := IsPGroup.of_card (p := 2) (n := n) hN
  have hQ := card_frattini_quotient_two_pow_rank hp
  have hdiv := (frattini N).card_quotient_dvd_card
  rw [hQ, hN] at hdiv
  have hd := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  refine ⟨hd, ?_⟩
  have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
  rw [hN, hQ] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (Group.rank N))
  rw [← h, ← pow_add, Nat.add_sub_of_le hd]

/-- The Frattini subgroup order follows from the rank and order of the group. -/
theorem card_frattini_of_order_sixty_four {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 64) :
    Group.rank N ≤ 6 ∧ Nat.card (frattini N) = 2 ^ (6 - Group.rank N) :=
  card_frattini_of_two_pow_card (n := 6) hN

/-- The number of involutive Frattini inverters per rotation of each rank. -/
def orderSixtyFourInverterCap (r : ℕ) : ℕ :=
  if r ≤ 3 then 48 else if r = 4 then 480 else if r = 5 then 240 else 1395

/-- Rank-specific bounds for the reflections at order 384. -/
theorem card_order_sixty_four_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 64) (a : MulAut N)
    (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 4) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ orderSixtyFourInverterCap (Group.rank N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 6) hN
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
  obtain ⟨hr, hΦ⟩ := card_frattini_of_order_sixty_four hN
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hfcl := (card_frattini_fixed_le hp a ha).trans hF
  change Nat.card {x : Q // u x = x} ≤ 4 at hfcl
  have hfd : d ≤ 2 := by
    rw [hfcpow] at hfcl
    by_contra! h
    have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ d by omega)
    omega
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow] at hprod
  have hsprod : s * 2 ^ d ≤ 4 := hprod.symm.trans_le hF
  have hsplit := ternaryFixed_finrank_add_moving α hα
  rw [hdim] at hsplit
  change d + Module.finrank (ZMod 2) (ternaryMoving α) = Group.rank N at hsplit
  have hmov := ternary_moving_finrank_eq_two_or_four_or_six α hα hαne (hdim.symm ▸ hr)
  have hLift {k : ℕ} (hk : k = 1 ∨ k = 2)
      (hm : Module.finrank (ZMod 2) (ternaryMoving α) = 2 * k) :
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
        s ^ d * (2 ^ (6 - Group.rank N)) ^ k := by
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
  apply hb.trans
  have hM₁ (hm : Module.finrank (ZMod 2) (ternaryMoving α) = 2) (hf : d ≤ 1) :
      Nat.card (BinaryInverters α) ≤ 3 :=
    card_binary_inverters_le_three_of_moving_finrank α hα hf hm
  have hM₂ (hm : Module.finrank (ZMod 2) (ternaryMoving α) = 4) (hf : d ≤ 1) :
      Nat.card (BinaryInverters α) ≤ 30 :=
    card_binary_inverters_le_thirty_of_moving_finrank α hα hf hm
  have hK₆ (h : Group.rank N = 6) :
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ 1 := by
    have hc := card_ker_frattiniQuotientMulAut_dvd N
    rw [hΦ, h, show 6 - 6 = 0 by decide, pow_zero, one_pow] at hc
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (Nat.le_of_dvd (by decide) hc)
  rcases hmov with hm | hm | hm
  · have hK := hLift (Or.inl rfl : 1 = 1 ∨ 1 = 2) (show _ = 2 * 1 from hm)
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with hd | hd | hd
    · have hR : Group.rank N = 2 := by omega
      simp only [hd, hR, pow_zero, pow_one, one_mul] at hK
      exact (Nat.mul_le_mul (hM₁ hm (by omega)) hK).trans
        (by rw [hR]; decide)
    · have hR : Group.rank N = 3 := by omega
      have hs : s ≤ 2 := by rw [hd, pow_one] at hsprod; omega
      simp only [hd, hR, pow_one] at hK
      exact (Nat.mul_le_mul (hM₁ hm (by omega))
        (hK.trans (Nat.mul_le_mul_right _ hs))).trans (by rw [hR]; decide)
    · have hR : Group.rank N = 4 := by omega
      have hs : s ≤ 1 := by rw [hd] at hsprod; omega
      have hS : s ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hs _
      have hL := card_binary_inverters_le_six_mul_moving α hα hd
      have hL' := hL.trans (Nat.mul_le_mul_left _
        (card_binary_inverters_le_three (ternaryMovingRotation_cube α hα)
          (ternaryMovingRotation_free α hα) hm))
      simp only [hd, hR, pow_one] at hK
      exact (Nat.mul_le_mul hL'
        (hK.trans (Nat.mul_le_mul_right _ hS))).trans (by rw [hR]; decide)
  · have hK := hLift (Or.inr rfl : 2 = 1 ∨ 2 = 2) (show _ = 2 * 2 from hm)
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with hd | hd | hd
    · have hR : Group.rank N = 4 := by omega
      simp only [hd, hR, pow_zero, one_mul] at hK
      exact (Nat.mul_le_mul (hM₂ hm (by omega)) hK).trans (by rw [hR]; decide)
    · have hR : Group.rank N = 5 := by omega
      have hs : s ≤ 2 := by rw [hd, pow_one] at hsprod; omega
      simp only [hd, hR, pow_one] at hK
      exact (Nat.mul_le_mul (hM₂ hm (by omega))
        (hK.trans (Nat.mul_le_mul_right _ hs))).trans (by rw [hR]; decide)
    · have hR : Group.rank N = 6 := by omega
      have hL := card_binary_inverters_le_six_mul_moving α hα hd
      have hcube := ternaryMovingRotation_cube α hα
      have hfree := ternaryMovingRotation_free α hα
      let : Module.Finite (ZMod 2) (ternaryMoving α) := Module.Finite.of_finite
      have hL' := hL.trans (Nat.mul_le_mul_left _
        (card_binary_inverters_le_thirty hcube hfree hm
          (five_le_card_invariant_binary_planes (ternaryMovingRotation α hα) hcube hfree hm)))
      exact (Nat.mul_le_mul hL' (hK₆ hR)).trans (by rw [hR]; decide)
  · have hR : Group.rank N = 6 := by omega
    have hL := card_binary_inverters_le_1395_of_moving_finrank α hα (by omega) hm
    exact (Nat.mul_le_mul hL (hK₆ hR)).trans (by rw [hR]; decide)

end Erdos1160

/-- info: 'Erdos1160.card_order_sixty_four_inverters_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order_sixty_four_inverters_le
