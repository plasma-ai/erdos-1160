module

public import Erdos1160.PrimeBinaryCover
import all Erdos1160.PrimeBinaryCover
import all Erdos1160.BinaryGLPrimePart
import Erdos1160.CyclicTwoExtensionCount
import Erdos1160.FrattiniSylowTwo
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order1024ClassBound
import all Erdos1160.Order12288MixedSylowCount
import Erdos1160.Order24576Count
import all Erdos1160.Order24576RankReduction
import all Erdos1160.Order24576WeightedMixedCount
import all Erdos1160.Order34816Count
import all Erdos1160.Order3584RankEightDihedral

/-!
# Binary kernels counted by rank

The high ranks allow more actions but have fewer kernels. Sum over
the generator rank before comparing with the binary lower bound.
-/

@[expose] public section

open Finset GroupExtension

namespace Erdos1160.PrimeBinary

variable {p r b : ℕ} [Fact p.Prime]

private theorem by_rank {n : ℕ} {Q : Type} [Group Q] (C W : ℕ → ℕ)
    (hC : ∀ d ≤ r, gWith (fun N => Group.rank N = d) (2 ^ r) ≤ C d)
    (hW : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ r →
      gWith (fun E => Nonempty (GroupExtension N E Q)) n ≤ W (Group.rank N)) :
    gWith (ExtensionOfKernelOrder (2 ^ r) Q) n ≤ ∑ d : Fin (r + 1), C d.val * W d.val := by
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let F (d : Fin (r + 1)) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ r ∧ Group.rank N = d.val ∧ P N E
  refine le_trans (Higman.gWith_le_sum_of_order_cover F ?_) (sum_le_sum ?_)
  · rintro G _ ⟨N, hN, h⟩
    have := rank_le_of_card_two_pow N hN
    exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, h⟩
  · intro d _
    apply le_trans _ (Nat.mul_le_mul_right _ (hC d.val (by omega)))
    apply gWith_by_restricted_kernel_le _ P
    · rintro _ _ _ e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · exact fun N hN hd => hd ▸ hW N hN

/-- If the rank is below three times the prime, the factorial in the
linear group order contributes no further factor at this prime. -/
theorem sylow_le_of_rank_lt {N : Type*} [Group N] [Finite N] (hp5 : 5 ≤ p)
    (hN : IsPGroup 2 N) (hd : Group.rank N < 3 * p) (R : Sylow p (MulAut N)) :
    Nat.card R ≤ 2 ^ Group.rank N := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  let d := Group.rank N
  refine le_trans (Nat.le_of_dvd (pow_pos hp.pos _)
    (card_sylow_mulAut_dvd_gl_prime_part hp2 hN R)) ?_
  obtain ⟨e, he, hpow, hcheck⟩ := Higman.exists_two_pow_period hp hp2
  have hgt : 1 < (2 : ℕ) ^ e := Nat.one_lt_pow (by omega) (by decide)
  have he3 : 3 ≤ e := by
    by_contra! h
    have hdiv := (Nat.modEq_iff_dvd' hgt.le).mp hpow.symm
    rw [show e = 2 by omega] at hdiv
    have := Nat.le_of_dvd (by decide) hdiv
    omega
  have hf : ¬ p ∣ (d / e).factorial := by
    rw [hp.dvd_factorial]
    intro h
    have := (Nat.mul_le_mul he3 h).trans (Nat.mul_div_le d e)
    exact hd.not_ge this
  have hbase : p ^ ((2 : ℕ) ^ e - 1).factorization p ≤ 2 ^ e :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (Nat.ordProj_dvd _ _)).trans (Nat.sub_le _ _)
  change p ^ (Higman.glCard d).factorization p ≤ 2 ^ d
  rw [Higman.factorization_glCard_odd_period_general hp hp2 he hpow hcheck,
    Nat.factorization_eq_zero_of_not_dvd hf, add_zero, mul_comm (d / e), pow_mul]
  exact (Nat.pow_le_pow_left hbase _).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.mul_div_le d e))

private theorem binary_thirteen : g (2 ^ 13) ≤ 2 ^ 153 := by
  have h := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 13) (by decide)
  have h₁ : 2 * g (2 ^ 13) ≤ 13257553630957964722663143679828814372996312565 :=
    h.trans order24576_count_le
  omega

private noncomputable def smallKernelCap (n r : ℕ) : ℕ :=
  if n ≤ 10 then 2 ^ 60 else
  if n = 11 then order2048RankCap r else
  if n = 12 then weightedKernelCap r else 2 ^ 153

private theorem small_kernel_cap {n : ℕ} (hn : n ≤ 13) (r : ℕ) (hr : r ≤ n) :
    gWith (fun N => Group.rank N = r) (2 ^ n) ≤ smallKernelCap n r := by
  have h : gWith (fun N => Group.rank N = r) (2 ^ n) ≤ g (2 ^ n) :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
  unfold smallKernelCap
  split
  · rename_i h₁
    exact h.trans ((g_pow_mono h₁).trans order1024_classes_le_two_pow60)
  split
  · subst n
    exact order2048_rank_le r hr
  split
  · subst n
    exact weighted_kernel_cap_le r hr
  exact h.trans ((g_pow_mono hn).trans binary_thirteen)

private theorem sylow_rank_bound {N : Type*} [Group N] [Finite N] (hp2 : p ≠ 2)
    (hN : IsPGroup 2 N) (hd : Group.rank N ≤ 14) (R : Sylow p (MulAut N)) :
    Nat.card R ≤ 2 ^ (Group.rank N + 1) := by
  by_cases hp3 : p = 3
  · subst p
    have h : ∀ d : Fin 15, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤
        2 ^ (d.val + 1) := by decide +kernel
    have hdiv := card_sylow_three_mulAut_dvd_three_pow_frattini hN R
    exact (Nat.le_of_dvd (by positivity) hdiv).trans (h ⟨Group.rank N, by omega⟩)
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra! h
    have : p = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (this ▸ hp)
  exact (sylow_le_of_rank_lt hp5 hN (by omega) R).trans
    (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _))

private def dihedralCost (r d : ℕ) : ℕ :=
  2 ^ (d + 1) * (binaryInvolutionSum d * 2 ^ (d * (r - d))) * 2 ^ r

private def affineCost (r d : ℕ) : ℕ := 2 ^ d * (2 ^ r) ^ d * 2 ^ r

private theorem dihedral_by_rank (hp2 : p ≠ 2) (hr : r ≤ 14) {C : ℕ → ℕ}
    (hC : ∀ d ≤ r, gWith (fun N => Group.rank N = d) (2 ^ r) ≤ C d) :
    gWith (ExtensionOfKernelOrder (2 ^ r) (DihedralGroup p)) (2 ^ (r + 1) * p) ≤
      ∑ d : Fin (r + 1), C d.val * dihedralCost r d.val := by
  apply by_rank _ _ hC
  intro N hN
  let R : Sylow p (MulAut N) := default
  have hd := rank_le_of_card_two_pow N hN
  have hR := sylow_rank_bound hp2 (IsPGroup.of_card hN) (hd.trans hr) R
  have h := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N (by omega : p ≠ 2) hN R
  rw [hN, ← mul_assoc, ← pow_succ] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR))

private theorem affine_by_rank (hp : 5 ≤ p) (hr : r ≤ 14) {C : ℕ → ℕ}
    (hC : ∀ d ≤ r, gWith (fun N => Group.rank N = d) (2 ^ r) ≤ C d) :
    gWith (ExtensionOfKernelOrder (2 ^ r)
      (CyclicPrime p ⋊[action p b] CyclicPrime (2 ^ b))) (2 ^ (r + b) * p) ≤
      ∑ d : Fin (r + 1), C d.val * affineCost r d.val := by
  apply by_rank _ _ hC
  intro N hN
  let R : Sylow p (MulAut N) := default
  have hd := rank_le_of_card_two_pow N hN
  have hR := sylow_le_of_rank_lt hp (IsPGroup.of_card hN) (by omega) R
  have h := gWith_primeAffine_fixed_kernel_le_of_sylow (action p b) N (by omega : p ≠ 2) hN R
  have ha := card_mulAut_le_card_pow_rank N
  rw [hN] at ha
  rw [hN, mul_comm p, ← mul_assoc, ← pow_add] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR ha))

private theorem large_image {a k : ℕ} (hp : 5 ≤ p) (hk : k ≤ 14) (hb : b ≤ a) (hr : a - b ≤ k) :
    gWith (ExtensionOfKernelOrder (2 ^ (a - b))
      (CyclicPrime p ⋊[action p b] CyclicPrime (2 ^ b))) (2 ^ a * p) ≤
      g (2 ^ k) * affineCost k k := by
  have hL (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ (a - b)) (R : Sylow p (MulAut N)) :
      Nat.card R ≤ 2 ^ k := by
    have hd := (rank_le_of_card_two_pow N hN).trans hr
    exact (sylow_le_of_rank_lt hp (IsPGroup.of_card hN) (by omega) R).trans
      (Nat.pow_le_pow_right Nat.two_pos hd)
  apply (affine_le (by omega : p ≠ 2) hb hL).trans
  refine Nat.mul_le_mul (g_pow_mono hr) ?_
  rw [affineCost, ← pow_mul, ← pow_mul]
  gcongr

/-- The rank sum for the dihedral quotient uses kernels of order 4096. -/
theorem thirteen_le (hp2 : p ≠ 2) : g (2 ^ 13 * p) ≤ 14 * 2 ^ 191 := by
  refine count_le_of_branches (a := 13) (B := 2 ^ 191) hp2 ?_ ?_ ?_
  · apply (normal_le hp2 (fun _ hP S => card_sylow_odd_prime_mulAut_le_four_pow hp2 hP S)).trans
    exact (Nat.mul_le_mul_left _ binary_thirteen).trans (by decide)
  · intro _
    exact (dihedral_by_rank hp2 (r := 12) (by decide) weighted_kernel_cap_le).trans
      (by decide +kernel)
  · intro b hb hba h4
    have hp : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    by_cases h : b = 2
    · subst b
      exact (affine_by_rank (b := 2) hp (r := 11) (by decide) order2048_rank_le).trans
        (by decide +kernel)
    exact (large_image hp (k := 10) (by decide) hba (by omega)).trans
      ((Nat.mul_le_mul_right _ order1024_classes_le_two_pow60).trans (by decide))

theorem thirteen (hp2 : p ≠ 2) : g (2 ^ 13 * p) < g (2 ^ 16) :=
  lt_of_le_of_lt (thirteen_le hp2)
    (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 16))

private theorem sylow_two_by_rank (P : Type*) [Group P] [Finite P] {n : ℕ}
    (hcard : Nat.card P = 2 ^ n) (R : Sylow 2 (MulAut P)) :
    Nat.card R ≤
      2 ^ (Group.rank P * (Group.rank P - 1) / 2 + Group.rank P * (n - Group.rank P)) := by
  have hP : IsPGroup 2 P := IsPGroup.of_card hcard
  let f := frattiniQuotientMulAut P
  let d := Group.rank P
  obtain ⟨S, hS⟩ := (R.isPGroup'.map f).exists_le_sylow
  let t : Set (MulAut (P ⧸ frattini P)) := S
  have hsub : (R : Set (MulAut P)) ⊆ f ⁻¹' t :=
    fun _ hx => hS (Subgroup.mem_map_of_mem f hx)
  have ht : Nat.card t = 2 ^ (d * (d - 1) / 2) := by
    change Nat.card S = _
    rw [S.card_eq_multiplicity, card_mulAut_frattini_quotient_eq_glCard hP,
      Higman.factorization_glCard_two]
  calc
    Nat.card R ≤ Nat.card (f ⁻¹' t : Set (MulAut P)) := by
      exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ ≤ Nat.card t * 2 ^ (d * (n - d)) := card_preimage_frattiniQuotientMulAut_le P hP hcard t
    _ = 2 ^ (d * (d - 1) / 2 + d * (n - d)) := by rw [ht, ← pow_add]

private def binaryCost (r d : ℕ) : ℕ :=
  2 ^ (d * (d - 1) / 2 + d * (r - d)) * 2 ^ r

private theorem binary_by_rank {C : ℕ → ℕ}
    (hC : ∀ d ≤ r, gWith (fun N => Group.rank N = d) (2 ^ r) ≤ C d) :
    g (2 ^ (r + 1)) ≤ ∑ d : Fin (r + 1), C d.val * binaryCost r d.val := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := ExtensionOfKernelOrder (2 ^ r) (CyclicPrime 2)
  have hcov : g (2 ^ (r + 1)) ≤ gWith P (2 ^ (r + 1)) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    intro G hG
    change Nat.card G = 2 ^ (r + 1) at hG
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := r)
      (by rw [hG]; exact pow_dvd_pow 2 (Nat.le_succ r))
    have hi : H.index = 2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
      rw [← pow_succ, ← hH, H.card_mul_index, hG]
    let : H.Normal := H.normal_of_index_eq_two hi
    let e : G ⧸ H ≃* CyclicPrime 2 := mulEquivOfPrimeCardEq (H.index_eq_card.symm.trans hi)
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    refine ⟨hG, ?_⟩
    unfold P
    rw [← hH]
    exact extensionOfKernelOrder_of_quotient H e
  apply hcov.trans
  apply by_rank _ _ hC
  intro N hN
  let R : Sylow 2 (MulAut N) := default
  have h := gWith_cyclicTwo_fixed_kernel_le N R
  rw [hN, mul_comm 2, ← pow_succ] at h
  exact h.trans (Nat.mul_le_mul_right _ (sylow_two_by_rank N hN R))

/-- Count the groups of order 16384 via subgroups of index two. -/
theorem binary_fourteen_rank : g (2 ^ 14) ≤ 2 ^ 222 :=
  (binary_by_rank (r := 13) (rank_classes_le _ order8192_exceptional_le)).trans (by decide +kernel)

/-- The rank sum for the dihedral quotient uses kernels of order 8192. -/
theorem fourteen_le (hp2 : p ≠ 2) : g (2 ^ 14 * p) ≤ 15 * 2 ^ 237 := by
  refine count_le_of_branches (a := 14) (B := 2 ^ 237) hp2 ?_ ?_ ?_
  · apply (normal_le hp2 (L := 2 ^ 15) ?_).trans
    · exact (Nat.mul_le_mul_left _ binary_fourteen_rank).trans (by decide)
    intro N hN R
    have hd := rank_le_of_card_two_pow N hN
    exact (sylow_rank_bound hp2 (IsPGroup.of_card hN) hd R).trans
      (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ hd))
  · intro _
    exact (dihedral_by_rank hp2 (r := 13) (by decide)
      (rank_classes_le _ order8192_exceptional_le)).trans (by decide +kernel)
  · intro b hb hba h4
    have hp : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    by_cases h : b = 2
    · subst b
      exact (affine_by_rank (b := 2) hp (r := 12) (by decide) weighted_kernel_cap_le).trans
        (by decide +kernel)
    exact (large_image hp (k := 11) (by decide) hba (by omega)).trans
      ((Nat.mul_le_mul_right _ binary_eleven).trans (by decide))

theorem fourteen (hp2 : p ≠ 2) : g (2 ^ 14 * p) < g (2 ^ 17) :=
  lt_of_le_of_lt (fourteen_le hp2)
    (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 17))

/-- No upper bound on the odd prime is needed in either range. -/
theorem pointwise {a m : ℕ} (hp2 : p ≠ 2) (hm : 16 ≤ m)
    (ha : a ≤ 13 ∨ a = 14 ∧ 17 ≤ m) : g (2 ^ a * p) < g (2 ^ m) := by
  rcases ha with h | ⟨rfl, h⟩
  · apply lt_of_lt_of_le _ (g_pow_mono hm)
    rcases h.lt_or_eq with h | rfl
    · exact through_twelve hp2 (by omega)
    exact thirteen hp2
  exact lt_of_lt_of_le (fourteen hp2) (g_pow_mono h)

end Erdos1160.PrimeBinary

/-- info: 'Erdos1160.PrimeBinary.thirteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimeBinary.thirteen

/-- info: 'Erdos1160.PrimeBinary.binary_fourteen_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimeBinary.binary_fourteen_rank

/-- info: 'Erdos1160.PrimeBinary.fourteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimeBinary.fourteen

/-- info: 'Erdos1160.PrimeBinary.pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimeBinary.pointwise
