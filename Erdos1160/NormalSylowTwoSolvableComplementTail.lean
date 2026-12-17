module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.LargeOddPartCubicLinearKernelBudget
public import Erdos1160.NormalSylowTwoNilpotentComplementTail
public import Erdos1160.OddElementaryRelatorFiberCount
public import Erdos1160.SolvableOddActionRepresentatives

/-!
# The normal Sylow two tail with solvable odd complements
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

/-- A finite group has a normal Sylow two-subgroup and a solvable subgroup
of the specified order. At the odd part of the order, this subgroup is a complement. -/
def HasNormalSylowTwoWithSolvableComplement (b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasNormalSylowTwo G ∧ ∃ H : Subgroup G, Nat.card H = b ∧ Group.IsSolvable H

/-- A uniform bound on representatives of actions of solvable odd complements
can be summed over all possible kernel and complement classes. -/
theorem normal_sylow_two_solvable_complement_classes_le_of_representatives
    (a b B : ℕ) (hb : Odd b)
    (hB : ∀ N H : FiniteGrp.{0}, Nat.card N = 2 ^ a → Nat.card H = b → Group.IsSolvable H →
      ∃ (I : Type) (_ : Finite I) (ψ : I → (H →* MulAut N)), Nat.card I ≤ B ∧
        ∀ φ : H →* MulAut N, ∃ i, Nonempty (N ⋊[φ] H ≃* N ⋊[ψ i] H)) :
    gWith (HasNormalSylowTwoWithSolvableComplement b) (2 ^ a * b) ≤
      g (2 ^ a) * (gWith (fun H => Group.IsSolvable H) b * B) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcover : gWith (HasNormalSylowTwoWithSolvableComplement b) (2 ^ a * b) ≤
      gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧ True ∧
        ∃ H : FiniteGrp.{0}, Nat.card H = b ∧ Group.IsSolvable H ∧
          ∃ φ : H →* MulAut N, Nonempty (G ≃* N ⋊[φ] H)) (2 ^ a * b) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, ⟨P, hP⟩, H, hH, hsolv⟩
    let : (P : Subgroup G).Normal := hP
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P hG hb.not_two_dvd_nat).1
    have hcop : (2 ^ a).Coprime b := (Nat.coprime_two_left.mpr hb).pow_left a
    have hcomp : (P : Subgroup G).IsComplement' H :=
      Subgroup.isComplement'_of_coprime (by rw [hcard, hH, hG]) (by rw [hcard, hH]; exact hcop)
    have hnormalizes : H ≤ Subgroup.normalizer ((P : Subgroup G) : Set G) :=
      P.toSubgroup.normalizer_eq_top ▸ le_top
    let φ := P.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
    exact ⟨hG, FiniteGrp.of P, hcard, trivial, FiniteGrp.of H, hH, hsolv, φ,
      ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩
  have h := gWith_semidirect_classes_le (fun _ => True) (fun H => Group.IsSolvable H) (2 ^ a) b B
    (fun N H hN _ hH hsolv => by
      obtain ⟨I, hI, ψ, hcard, hψ⟩ := hB N H hN hH hsolv
      exact gWith_fixed_semidirect_le_of_representatives N H (2 ^ a * b) B ψ hcard hψ)
  simpa [gWith, g] using hcover.trans h

/-- A nilpotent odd complement is solvable. -/
theorem HasNormalSylowTwoWithNilpotentComplement.to_solvable {b : ℕ} {G : FiniteGrp.{0}}
    (h : HasNormalSylowTwoWithNilpotentComplement b G) :
    HasNormalSylowTwoWithSolvableComplement b G := by
  obtain ⟨hTwo, H, hH, hnil⟩ := h
  let : Group.IsNilpotent H := hnil
  exact ⟨hTwo, H, hH, inferInstance⟩

/-- Actions of an odd solvable complement on a binary kernel have at most
the stated number of representatives up to an isomorphism of split extensions. -/
theorem exists_solvable_complement_action_representatives
    {N H : Type} [Group N] [Finite N] [Group H] [Finite H] [Group.IsSolvable H]
    {a : ℕ} (hN : Nat.card N = 2 ^ a) (hOdd : Odd (Nat.card H)) :
    ∃ (I : Type) (_ : Finite I) (ψ : I → (H →* MulAut N)),
      Nat.card I ≤ Nat.card H ^ (2 * a) ∧
        ∀ φ : H →* MulAut N, ∃ i, Nonempty (N ⋊[φ] H ≃* N ⋊[ψ i] H) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hcap (p : ℕ) (P : Subgroup (MulAut N)) (hp : p.Prime) (hp2 : p ≠ 2)
      (hP : IsPGroup p P) : Nat.card P ≤ 4 ^ a := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, hS⟩ := hP.exists_le_sylow
    exact (Subgroup.card_le_of_le hS).trans
      (card_sylow_odd_prime_mulAut_le_four_pow hp2 hN S)
  obtain ⟨I, hI, ψ, hcard, hrep⟩ :=
    exists_solvable_odd_hom_representatives H (MulAut N) hOdd (4 ^ a) hcap
  refine ⟨I, hI, ψ, hcard.trans (primary_action_product_weight_le a _ Nat.card_pos.ne'), fun φ => ?_⟩
  obtain ⟨i, u, hu⟩ := hrep φ
  have hcongr : (MulAut.conj u).toMonoidHom.comp
      (φ.comp (MulEquiv.refl H).symm.toMonoidHom) = ψ i := by
    convert hu using 1
    ext x y
    rfl
  refine ⟨i, ⟨?_⟩⟩
  rw [← hcongr]
  exact SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl H)

/-- Count groups with a normal Sylow two-subgroup and a solvable odd complement. -/
theorem normal_sylow_two_solvable_complement_classes_le (a b : ℕ) (hb : Odd b) :
    gWith (HasNormalSylowTwoWithSolvableComplement b) (2 ^ a * b) ≤
      g (2 ^ a) * (gWith (fun H => Group.IsSolvable H) b * b ^ (2 * a)) := by
  apply normal_sylow_two_solvable_complement_classes_le_of_representatives a b _ hb
  intro N H hN hH hsolv
  let : Group.IsSolvable H := hsolv
  obtain ⟨I, hI, ψ, hcard, hψ⟩ :=
    exists_solvable_complement_action_representatives hN (hH.symm ▸ hb)
  change Nat.card I ≤ Nat.card H ^ (2 * a) at hcard
  exact ⟨I, hI, ψ, hH ▸ hcard, hψ⟩

/-- Classes with a normal Sylow two-subgroup and solvable odd complement
fit the same large odd-part allowance as the nilpotent-complement classes. -/
theorem mul_sum_large_normal_sylow_two_solvable_complement_classes_le
    {M C m L : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m)
    (hM : 56 * M ≤ 55 * m) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (HasNormalSylowTwoWithSolvableComplement (oddPart n)) n) ≤ g (2 ^ m) := by
  apply mul_sum_large_classes_le_of_cubic_linear_kernel_bound hpower _ hm hM hbudget
  intro a b hb17 hb
  have hoddPart : oddPart (b * 2 ^ a) = b := by
    rw [mul_comm b _, oddPart, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hb.not_two_dvd_nat]
  rw [hoddPart, mul_comm b]
  have hcount := normal_sylow_two_solvable_complement_classes_le a b hb
  have hlog : 0 ≤ Real.logb 2 b :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ b by omega))
  have hcomplement : (gWith (fun H => Group.IsSolvable H) b : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) :=
    (odd_solvable_count_le_log_cubic_of_relator_fibers oddElementaryRelatorFiberBound hb).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlog]))
  calc
    _ ≤ (g (2 ^ a) : ℝ) * ((gWith (fun H => Group.IsSolvable H) b : ℝ) *
        (b : ℝ) ^ (2 * a)) := by exact_mod_cast hcount
    _ ≤ (g (2 ^ a) : ℝ) * ((2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) *
        (b : ℝ) ^ (2 * a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcomplement (by positivity)) (by positivity)
    _ = _ := by ring

end Erdos1160

/-- info: 'Erdos1160.exists_solvable_complement_action_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_solvable_complement_action_representatives

/-- info: 'Erdos1160.mul_sum_large_normal_sylow_two_solvable_complement_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_normal_sylow_two_solvable_complement_classes_le
