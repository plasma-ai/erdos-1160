module

public import Erdos1160.Order1536SixteenFixedDihedral
public import Erdos1160.PointwiseFrattiniRotationCentralizer
public import Erdos1160.ElementaryFrattiniCardFour
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderThreeCyclicFourFrattini
import all Erdos1160.Order256SixteenFixedInverters

/-!
# Sixteen rotation-fixed elements with noncentral Frattini subgroup at rank six

A noncentral order-four Frattini subgroup is cyclic. Every order-three
rotation fixes it pointwise, so only the two fixed quotient coordinates
contribute to the centralizing automorphism lifts.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- The noncentral Frattini subgroup of a rank-six group of order 256 is cyclic of order four. -/
theorem order256_rank_six_noncentral_frattini_cyclic {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 256) (hr : Group.rank N = 6) (hNC : ¬ frattini N ≤ center N) :
    Nonempty (frattini N ≃* Multiplicative (ZMod 4)) := by
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hq := card_frattini_quotient_two_pow_rank hp
  have hcard := (frattini N).card_eq_card_quotient_mul_card_subgroup
  rw [hN, hq, hr] at hcard
  have hΦ : Nat.card (frattini N) = 4 := by omega
  rcases order_four_models (frattini N) hΦ with h | ⟨⟨e⟩⟩
  · exact h
  · apply (hNC (frattini_le_center_of_elementary_card_four hp hΦ ?_)).elim
    intro z
    apply e.injective
    rw [map_pow, map_one]
    exact (by decide : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1) (e z)

/-- The relevant kernel classes have rank six and noncentral Frattini
subgroup, and admit a cubic automorphism with sixteen fixed elements. -/
def HasRankSixNoncentralCyclicRotation16 (N : FiniteGrp.{0}) : Prop :=
  Group.rank N = 6 ∧ Nonempty (frattini N ≃* Multiplicative (ZMod 4)) ∧
    ¬ frattini N ≤ center N ∧
    ∃ a : MulAut N, orderOf a = 3 ∧ Nat.card {x : N // a x = x} = 16

/-- At rank six, a rotation fixing the order-four Frattini subgroup
pointwise and fixing sixteen elements has at most 2880 reflection actions. -/
theorem card_order256_rank_six_sixteen_fixed_inverters_le_of_pointwise
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 6)
    (hΦ : Nat.card (frattini N) = 4) (a : MulAut N)
    (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 16)
    (hpoint : ∀ z : frattini N, a (z : N) = z) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ 2880 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let ρ := f a
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hρ : ρ ^ 3 = 1 := by
    change f a ^ 3 = 1
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e ρ
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    change (binaryMulAutLinearEquiv V (MulAut.congr e ρ)) ^ 3 = 1
    rw [← map_pow, ← map_pow, hρ, map_one, map_one]
  have hd : Module.finrank (ZMod 2) V = 6 := by
    simp [V, Module.finrank_fintype_fun_eq_card, hr]
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  have hfixΦ : Nat.card {x : frattini N // a (x : N) = (x : N)} = 4 := by
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hpoint)).trans hΦ
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // ρ x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // ρ x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hF, hfixΦ, hfcpow] at hprod
  have hfd : d = 2 := by
    have hpw : 2 ^ d = 4 := by omega
    exact Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
      (hpw.trans (by decide : (2 : ℕ) ^ 2 = 4).symm)
  have hm : Module.finrank (ZMod 2) (ternaryMoving α) = 4 := by
    have h := ternaryFixed_finrank_add_moving α hα
    change d + Module.finrank (ZMod 2) (ternaryMoving α) = _ at h
    omega
  have hLift := card_frattini_kernel_centralizer_le_of_pointwise hp a ha e hpoint
  change Nat.card ((centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
    Nat.card (frattini N) ^ d at hLift
  rw [hΦ, hfd] at hLift
  have hInv :
      Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * ρ = ρ⁻¹ * b} = Nat.card (BinaryInverters α) := by
    rw [← card_binary_mulAut_inverters_eq A]
    apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
    intro b
    change (b ^ 2 = 1 ∧ b * ρ = ρ⁻¹ * b) ↔
      (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e ρ =
        (MulAut.congr e ρ)⁻¹ * MulAut.congr e b)
    simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul,
      (MulAut.congr e).injective.eq_iff]
  let M := ternaryMoving α
  let τ := ternaryMovingRotation α hα
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  have hτ := ternaryMovingRotation_cube α hα
  have hτfree := ternaryMovingRotation_free α hα
  have hL := card_binary_inverters_le_fixed_mul_moving α hα
  change Nat.card (BinaryInverters α) ≤ fixedInvolutionCap d * Nat.card (BinaryInverters τ) at hL
  have hB := hL.trans (Nat.mul_le_mul_left _
    (card_binary_inverters_le_thirty hτ hτfree hm
      (five_le_card_invariant_binary_planes τ hτ hτfree hm)))
  rw [hfd] at hB
  have h := card_inverters_le_of_hom f a
  rw [hInv] at h
  exact h.trans ((Nat.mul_le_mul hB hLift).trans (by decide +kernel))

/-- A cubic automorphism fixes a cyclic order-four Frattini subgroup, so
the pointwise inverter bound applies. -/
theorem card_order256_rank_six_cyclic_sixteen_fixed_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 6)
    (u : frattini N ≃* Multiplicative (ZMod 4)) (a : MulAut N)
    (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 16) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ 2880 := by
  have hΦ : Nat.card (frattini N) = 4 := by
    rw [Nat.card_congr u.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact card_order256_rank_six_sixteen_fixed_inverters_le_of_pointwise hN hr hΦ a ha hF
    (rotation_fixes_cyclicFour_frattini u a ha)

/-- Over a cyclic-Frattini rank-six kernel, the sixteen-fixed rotations,
reflections, and squares give at most 1,843,200 classes. -/
theorem gWith_sixteen_fixed_cyclic_frattini_rank_six_kernel_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 256) (hr : Group.rank N = 6) (u : frattini N ≃* Multiplicative (ZMod 4)) :
    gWith (HasExactFixedDihedralRotation N 16) 1536 ≤ 1843200 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 8 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hP : (Nat.card P - 1) / 2 ≤ 40 := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    rw [hr] at hcard
    exact (Nat.div_le_div_right (Nat.sub_le_sub_right hcard 1)).trans (by decide +kernel)
  have h := gWith_exactFixed_dihedral_rotation_le N hN' (by decide : 16 < 2 ^ 8) P hP
    (fun a ha hF => card_order256_rank_six_cyclic_sixteen_fixed_inverters_le hN hr u a ha hF)
  rwa [hN] at h

/-- The noncentral rank-six contribution is bounded by the checked weight
times the number of eligible kernel classes. -/
theorem gWith_order1536_sixteen_fixed_noncentral_rank_six_le_of_kernel_bound
    (B : ℕ) (hB : gWith HasRankSixNoncentralCyclicRotation16 256 ≤ B) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      (¬ frattini N ≤ center N) ∧ HasExactFixedDihedralRotation N 16 E) 1536 ≤ B * 1843200 := by
  let R := HasRankSixNoncentralCyclicRotation16
  let P (N E : FiniteGrp.{0}) := HasExactFixedDihedralRotation N 16 E
  let Q (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
    Group.rank N = 6 ∧ (¬ frattini N ≤ center N) ∧ P N E
  let Q' (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ R N ∧ P N E
  have hcover : classesWith Q 1536 ⊆ classesWith Q' 1536 := by
    rintro _ ⟨E, ⟨hE, N, hN, hr, hNC, S, d, hf⟩, rfl⟩
    have hu := order256_rank_six_noncentral_frattini_cyclic hN hr hNC
    have hn : S.conjAct d.rotation ≠ 1 := by
      intro h
      rw [h] at hf
      simp [hN] at hf
    have ha : orderOf (S.conjAct d.rotation) = 3 := orderOf_eq_prime (by
      rw [← map_pow, d.rotation_cube, map_one]) hn
    exact ⟨E, ⟨hE, N, hN, ⟨hr, hu, hNC, S.conjAct d.rotation, ha, hf⟩, S, d, hf⟩, rfl⟩
  have hfiber := gWith_by_restricted_kernel_le R P 256 1536 1843200
    (fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h)
    (fun N hN ⟨hr, ⟨u⟩, _, _⟩ => gWith_sixteen_fixed_cyclic_frattini_rank_six_kernel_le N hN hr u)
  exact (Set.ncard_le_ncard hcover (classesWith_finite Q' 1536)).trans
    (hfiber.trans (Nat.mul_le_mul_right _ hB))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_noncentral_rank_six_le_of_kernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_noncentral_rank_six_le_of_kernel_bound
