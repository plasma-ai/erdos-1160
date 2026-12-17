module

public import Erdos1160.PowerSumNonzero
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

open Finset Polynomial

namespace Erdos1160

private theorem sum_taylor_eq_sum_hasse {K : Type*} [Field K]
    (U : Finset K) (f : K[X]) :
    ∑ u ∈ U, taylor u f =
      ∑ k ∈ range (f.natDegree + 1),
        C (∑ u ∈ U, u ^ k) * hasseDeriv k f := by
  ext j
  simp only [finsetSum_coeff, taylor_coeff, coeff_C_mul]
  have hDegree : (hasseDeriv j f).natDegree < f.natDegree + 1 :=
    ((natDegree_hasseDeriv_le f j).trans (Nat.sub_le _ _)).trans_lt (Nat.lt_succ_self _)
  simp_rw [eval_eq_sum_range' hDegree]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hasseDeriv_coeff, ← Finset.mul_sum]
  have hchoose : (k + j).choose j = (j + k).choose k := by
    calc
      (k + j).choose j = (k + j).choose (k + j - j) :=
        (Nat.choose_symm (Nat.le_add_left j k)).symm
      _ = (j + k).choose k := by rw [Nat.add_sub_cancel, Nat.add_comm]
  rw [hchoose, Nat.add_comm k j]
  exact mul_comm _ _

private theorem cast_choose_ne_zero {p d r : ℕ} [Fact p.Prime]
    (hr : r ≤ d) (hd : d < p) : (d.choose r : ZMod p) ≠ 0 := by
  intro hz
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hf : p ∣ d.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hr]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  exact (not_le_of_gt hd) ((Fact.out : p.Prime).dvd_factorial.mp hf)

private theorem differences_image_eq {K : Type*} [Field K] [DecidableEq K]
    (U : Finset K) (e : Equiv.Perm K)
    (he : ∀ x y, x - y ∈ U → e x - e y ∈ U) (x : K) :
    U.image (fun u => e (x + u) - e x) = U := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    apply he
    simpa using hu
  · rw [Finset.card_image_of_injective]
    intro u v h
    exact add_left_cancel (e.injective (sub_left_inj.mp h))

private theorem eval_sum_taylor_eq {K : Type*} [Field K] [DecidableEq K]
    (U : Finset K) (e : Equiv.Perm K)
    (he : ∀ x y, x - y ∈ U → e x - e y ∈ U)
    (f : K[X]) (hf : ∀ x, f.eval x = e x) (w : ℕ) (x : K) :
    (∑ u ∈ U, taylor u (f ^ w)).eval x =
      (∑ u ∈ U, (f + C u) ^ w).eval x := by
  let g : K → K := fun u => e (x + u) - e x
  have hg : Function.Injective g := by
    intro a b h
    exact add_left_cancel (e.injective (sub_left_inj.mp h))
  have himage : U.image g = U := differences_image_eq U e he x
  simp only [eval_finsetSum, taylor_eval, eval_pow, eval_add, eval_C, hf]
  conv_rhs => rw [← himage, Finset.sum_image (fun _ _ _ _ h => hg h)]
  apply Finset.sum_congr rfl
  intro u _
  dsimp [g]
  rw [add_sub_cancel]

/-- Compare the coefficient indexed by the least nonzero power sum in
the translated values of a suitable power of the interpolation polynomial. -/
private theorem natDegree_le_one_of_preserves_difference_of_power_sum
    {p : ℕ} [Fact p.Prime] (U : Finset (ZMod p)) (e : Equiv.Perm (ZMod p))
    (he : ∀ x y, x - y ∈ U → e x - e y ∈ U)
    (f : (ZMod p)[X]) (hf : ∀ x, f.eval x = e x)
    (hfp : f.natDegree < p) (r : ℕ) (hr : 0 < r)
    (hrp : 2 * r ≤ p - 1)
    (hm : ∑ u ∈ U, u ^ r ≠ 0)
    (hmin : ∀ k : ℕ, 0 < k → k < r → ∑ u ∈ U, u ^ k = 0) :
    f.natDegree ≤ 1 := by
  classical
  by_contra! hn
  let n := f.natDegree
  let w := (p - 1) / n
  let d := w * n
  have hn0 : 0 < n := by omega
  have hn' : n ≤ p - 1 := by omega
  have hw : 1 ≤ w := (Nat.le_div_iff_mul_le hn0).mpr (by simpa using hn')
  have hdp : d ≤ p - 1 := Nat.div_mul_le_self _ _
  have hdnext : p - 1 < (w + 1) * n :=
    (Nat.div_lt_iff_lt_mul hn0).mp (by omega)
  have hd2 : p - 1 < 2 * d := hdnext.trans_le (by
    rw [show 2 * d = (2 * w) * n by simp [d, Nat.mul_assoc]]
    exact Nat.mul_le_mul_right n (by omega))
  have hrd : r ≤ d := by omega
  let j := d - r
  have hjr : j + r = d := Nat.sub_add_cancel hrd
  let q := f ^ w
  have hq : q.natDegree = d := by simp [q, d, n, natDegree_pow, Nat.mul_comm]
  have hpoly : ∑ u ∈ U, taylor u q = ∑ u ∈ U, (f + C u) ^ w := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · exact eval_sum_taylor_eq U e he f hf w
    · rw [ZMod.card, max_lt_iff]
      refine ⟨lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (by omega : d < p),
        lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (by omega : d < p)⟩
      · intro u _
        rw [natDegree_taylor, hq]
      · intro u _
        simp [d, n, natDegree_pow, Nat.mul_comm]
  have hcomp :
      ∑ u ∈ U, (f + C u) ^ w = (∑ u ∈ U, taylor u (X ^ w)).comp f := by
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  rw [hcomp, sum_taylor_eq_sum_hasse, sum_taylor_eq_sum_hasse, Polynomial.sum_comp,
    natDegree_X_pow, hq] at hpoly
  have hc := congrArg (fun pol : (ZMod p)[X] => pol.coeff j) hpoly
  simp only [finsetSum_coeff, mul_comp, C_comp, coeff_C_mul] at hc
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hc
  simp only [hasseDeriv_zero', X_pow_comp] at hc
  have hsum := add_right_cancel hc
  have hl :
      (∑ k ∈ range d,
        (∑ u ∈ U, u ^ (k + 1)) * (hasseDeriv (k + 1) q).coeff j) =
      (∑ u ∈ U, u ^ r) * (d.choose r : ZMod p) * q.leadingCoeff := by
    rw [Finset.sum_eq_single (r - 1)]
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r), hasseDeriv_coeff, hjr, ← hq,
        coeff_natDegree, mul_assoc]
    · intro k _ hk
      rcases lt_or_gt_of_ne (show k + 1 ≠ r by omega) with hklt | hkgt
      · rw [hmin (k + 1) (by omega) hklt, zero_mul]
      · rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j + (k + 1)),
          mul_zero, mul_zero]
    · intro hk
      exact False.elim (hk (Finset.mem_range.mpr (by omega)))
  have hrhs :
      (∑ k ∈ range w,
        (∑ u ∈ U, u ^ (k + 1)) * ((hasseDeriv (k + 1) (X ^ w : (ZMod p)[X])).comp f).coeff j) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hkr : k + 1 < r
    · rw [hmin (k + 1) (by omega) hkr, zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
    have hwk : k + 1 ≤ w := by simpa using hk
    have hsplit : d = (w - (k + 1)) * n + (k + 1) * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hwk]
    have hmul : r < (k + 1) * n := by
      calc
        r ≤ k + 1 := by omega
        _ = (k + 1) * 1 := by simp
        _ < (k + 1) * n := Nat.mul_lt_mul_of_pos_left hn (by omega)
    refine lt_of_le_of_lt (natDegree_comp_le.trans ?_) (by omega : (w - (k + 1)) * n < j)
    exact Nat.mul_le_mul_right _ (by simpa using natDegree_hasseDeriv_le (X ^ w : (ZMod p)[X]) (k + 1))
  rw [hl, hrhs] at hsum
  have hq0 : q ≠ 0 := pow_ne_zero _ (by
    intro hf0
    rw [hf0, natDegree_zero] at hn
    omega)
  exact (mul_ne_zero (mul_ne_zero hm (cast_choose_ne_zero hrd (by omega))) (leadingCoeff_ne_zero.mpr hq0)) hsum

private theorem affine_of_small_preserved_differences {p : ℕ} [Fact p.Prime]
    (U : Finset (ZMod p)) (e : Equiv.Perm (ZMod p))
    (hU : U.Nonempty) (hzero : 0 ∉ U) (hcard : 2 * U.card ≤ p - 1)
    (he : ∀ x y, x - y ∈ U → e x - e y ∈ U) :
    ∃ a b : ZMod p, ∀ x, e x = a * x + b := by
  classical
  let f := Lagrange.interpolate Finset.univ id e
  have hf (x : ZMod p) : f.eval x = e x :=
    Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn (Finset.mem_univ x)
  have hfp : f.natDegree < p := by
    by_cases h : f = 0
    · simpa [h] using (Fact.out : p.Prime).pos
    apply (natDegree_lt_iff_degree_lt h).mpr
    simpa only [Finset.card_univ, ZMod.card] using
      (Lagrange.degree_interpolate_lt (s := Finset.univ) e Function.injective_id.injOn)
  obtain ⟨i, hi, hiU, hmi⟩ :=
    exists_nonzero_power_sum U hU (fun u hu hz => hzero (hz ▸ hu))
  have hs : ∃ k : ℕ, 0 < k ∧ ∑ u ∈ U, u ^ k ≠ 0 := ⟨i, hi, hmi⟩
  let r := Nat.find hs
  have hr : 0 < r := (Nat.find_spec hs).1
  have hmr : ∑ u ∈ U, u ^ r ≠ 0 := (Nat.find_spec hs).2
  have hri : r ≤ i := Nat.find_min' hs ⟨hi, hmi⟩
  have hmin (k : ℕ) (hk : 0 < k) (hkr : k < r) : ∑ u ∈ U, u ^ k = 0 := by
    by_contra hm
    exact Nat.find_min hs hkr ⟨hk, hm⟩
  have hdeg := natDegree_le_one_of_preserves_difference_of_power_sum U e he f hf hfp r hr
    (by omega : 2 * r ≤ p - 1) hmr hmin
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  exact ⟨a, b, fun x => by rw [← hf, hab]; simp⟩

/-- A permutation of a prime field that preserves a nontrivial set of
differences is affine. This is the polynomial argument of Peter Müller
(arXiv:math/0310200). -/
theorem affine_of_preserved_differences {p : ℕ} [Fact p.Prime]
    (U : Finset (ZMod p)) (e : Equiv.Perm (ZMod p))
    (hU : U.Nonempty) (hzero : 0 ∉ U) (hcard : U.card < p - 1)
    (he : ∀ x y, x - y ∈ U → e x - e y ∈ U) :
    ∃ a b : ZMod p, ∀ x, e x = a * x + b := by
  classical
  by_cases hsmall : 2 * U.card ≤ p - 1
  · exact affine_of_small_preserved_differences U e hU hzero hsmall he
  let Z := (Finset.univ : Finset (ZMod p)).erase 0
  let V := Z \ U
  have hsub : U ⊆ Z := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨fun hz => hzero (hz ▸ hu), Finset.mem_univ _⟩
  have hVcard : V.card = p - 1 - U.card := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp [Z, ZMod.card]
  have hV : V.Nonempty := Finset.card_pos.mp (by omega)
  have hVzero : 0 ∉ V := by simp [V, Z]
  have hVsmall : 2 * V.card ≤ p - 1 := by omega
  apply affine_of_small_preserved_differences V e hV hVzero hVsmall
  intro x y hxy
  obtain ⟨hx, hu⟩ := Finset.mem_sdiff.mp hxy
  have hn : e x - e y ≠ 0 := by
    rw [sub_ne_zero]
    exact fun hz => (Finset.mem_erase.mp hx).1 (sub_eq_zero.mpr (e.injective hz))
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩, ?_⟩
  intro hin
  rw [← differences_image_eq U e he y] at hin
  obtain ⟨u, hu', hu_eq⟩ := Finset.mem_image.mp hin
  have huv : u = x - y := by
    have := e.injective (sub_left_inj.mp hu_eq)
    rw [← this]
    exact (add_sub_cancel_left y u).symm
  exact hu (huv ▸ hu')

/-- info: 'Erdos1160.affine_of_preserved_differences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affine_of_preserved_differences

end Erdos1160
