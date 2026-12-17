module

public import Erdos1160.FixedKernelQuotientSum
public import Erdos1160.InductiveSplitKernelWindow
import Erdos1160.BoundedKernelGap
import all Erdos1160.CharacteristicIndexTwoSylowThree
import Erdos1160.PrimeGroupCode
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith

/-! # Counting split binary kernels of bounded order from the cumulative prefix -/

public section

open Finset

namespace Erdos1160

/-- A group admits a complemented normal 2-subgroup of order between two and $2^{54}$. -/
def HasSmallComplementedBinaryKernel (G : FiniteGrp.{0}) : Prop :=
  ∃ r ∈ Icc 1 54, ∃ N Q : Subgroup G, N.Normal ∧ Nat.card N = 2^r ∧ N.IsComplement' Q

private def smallSplitKernelCost (r z : ℕ) : ℕ := if r=1 then 0 else 26235+r^2*z

private theorem gWith_splitBinaryOrders_one_le (v n : ℕ) :
    gWith (HasSplitBinaryOrders 1 v) n ≤ g v := by
  have hcover := Higman.gWith_le_of_order_cover (P := HasSplitBinaryOrders 1 v)
    (Q := fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = v ∧ True ∧ HasSplitPresentation N Q E)
    (n := n) (by rintro _ _ ⟨N,hN,Q,hQ,h⟩; exact ⟨N,by simpa using hN,Q,hQ,trivial,h⟩)
  have hf := gWith_split_le_of_kernel_and_complement_bounds 2 v n 1 (fun _ => True) (by simp)
    (fun N Q hN _ _ => by
      apply gWith_split_le_of_representatives
      refine ⟨Unit,inferInstance,fun _ => 1,by simp,?_⟩
      intro φ
      have hφ : φ = 1 := MonoidHom.ext fun x => mulAut_eq_one_of_card_two hN (φ x)
      rw [hφ]
      exact ⟨(),⟨MulEquiv.refl _⟩⟩)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hg : g 2 ≤ 1 := by simpa using (PrimePresentation.g_prime_pow_le (p := 2) (n := 1))
  exact hcover.trans (hf.trans (by simpa using Nat.mul_le_mul_right (g v) hg))

private theorem gWith_smallSplitKernel_at_order_le {r z v n : ℕ} (hr : r ≤ 54) (hv : v ≤ 2^z) :
    gWith (HasSplitBinaryOrders r v) n ≤ 2^(smallSplitKernelCost r z)*g v := by
  by_cases h : r=1
  · subst r
    simpa [smallSplitKernelCost] using gWith_splitBinaryOrders_one_le v n
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have he : (r+1).choose 3 ≤ 26235 :=
      (Nat.choose_le_choose 3 (by omega : r+1 ≤ 55)).trans (by decide)
    have hbound (b : ℕ) (hb : (r+1).choose 3 ≤ b) : g (2^r) ≤ 2^b :=
      (PrimePresentation.g_prime_pow_le (p := 2) (n := r)).trans (Nat.pow_le_pow_right Nat.two_pos hb)
    have hg := hbound 26235 he
    calc
      _ ≤ g (2^r)*(g v*2^(r^2*z)) := gWith_splitBinaryOrders_le hv
      _ ≤ 2^26235*(g v*2^(r^2*z)) := Nat.mul_le_mul_right _ hg
      _ = _ := by
        rw [smallSplitKernelCost,ite_eq_right h,pow_add]
        have hcomm (a x y : ℕ) : a*(x*y) = (a*y)*x :=
          (Nat.mul_left_comm a x y).trans (Nat.mul_comm x (a*y))
        exact hcomm (2^26235) (g v) (2^(r^2*z))

private theorem small_split_kernel_gap {m r z : ℕ} (hm : 355 ≤ m)
    (hr₁ : 1 ≤ r) (hr : r ≤ 54) (he : r+z=m) :
    ((m/2 : ℕ) : ℝ)+(smallSplitKernelCost r z:ℝ)+higmanExponent (z+1)-(z:ℝ) ≤ higmanExponent m := by
  have hdiv : ((m/2 : ℕ) : ℝ) ≤ z := by exact_mod_cast (show m/2 ≤ z by omega)
  by_cases hr' : r=1
  · subst r
    rw [smallSplitKernelCost,ite_eq_left rfl,Nat.cast_zero,show z+1=m by omega]
    linarith
  · have h := boundedSplit_higman_gap (show 2≤r by omega) hr (show 355≤r+z by omega)
    rw [←he,smallSplitKernelCost,ite_eq_right hr']
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [h]

private theorem scaled_smallSplitKernel_sum_le {m M C r L : ℕ} (hm : 355 ≤ m)
    (hr₁ : 1 ≤ r) (hr : r ≤ 54) (hM : M ≤ m-54+1) (hC : C ≤ 16)
    (hL : 16*L ≤ 2^(m/2)) (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (HasSplitBinaryOrders r (n/2^r)) n) ≤ g (2^m) := by
  let z := m-r
  let e := smallSplitKernelCost r z
  have he : r+z=m := by dsimp [z]; omega
  have hzm : z < m := by dsimp [z]; omega
  have hz : 11 ≤ z := by dsimp [z]; omega
  have hMz : M ≤ z+1 := by dsimp [z]; omega
  have hsum : (∑ n ∈ Ico 1 (2^m), gWith (HasSplitBinaryOrders r (n/2^r)) n) ≤
      2^e*g (2^z) := by
    apply sum_le_mul_g_of_fixed_kernel_quotient_orders hz hzm (by rw [← pow_add,he]) hp
    · intro n hn
      have hnone (G : FiniteGrp.{0}) (hG : Nat.card G = n) : ¬ HasSplitBinaryOrders r (n/2^r) G := by
        rintro ⟨N,hN,Q,hQ,φ,⟨u⟩⟩
        have hcard : Nat.card G = Nat.card N*Nat.card Q :=
          (Nat.card_congr u.toEquiv).trans ((Nat.card_congr SemidirectProduct.equivProd).trans (Nat.card_prod N Q))
        exact hn ⟨Nat.card Q,hG.symm.trans (hcard.trans (by rw [hN]))⟩
      exact Nat.eq_zero_of_le_zero ((Higman.gWith_le_of_order_cover (Q := fun _ => False)
        (fun G hG h => hnone G hG h)).trans (by simp [gWith]))
    · intro v _ hvz
      rw [Nat.mul_div_cancel_left v (Nat.two_pow_pos r)]
      exact gWith_smallSplitKernel_at_order_le hr hvz.le
  apply (Nat.mul_le_mul_left L hsum).trans
  have hL' : (16:ℝ)*L ≤ (2:ℝ)^(m/2 : ℕ) := by exact_mod_cast hL
  have hg : (g (2^z):ℝ) ≤ 16*(2:ℝ)^(higmanExponent (z+1)-(z:ℝ)) :=
    (hpower z hMz).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))
  have hreal : (L:ℝ)*(2^e*(g (2^z):ℝ)) ≤ g (2^m) := by
    calc
      _ ≤ (L:ℝ)*(2^e*(16*2^(higmanExponent (z+1)-(z:ℝ)))) := by gcongr
      _ = (16*(L:ℝ))*2^e*2^(higmanExponent (z+1)-(z:ℝ)) := by ring
      _ ≤ (2:ℝ)^(m/2:ℕ)*2^e*2^(higmanExponent (z+1)-(z:ℝ)) := by gcongr
      _ = (2:ℝ)^(((m/2:ℕ):ℝ)+(e:ℝ)+higmanExponent (z+1)-(z:ℝ)) := by
        simp only [← Real.rpow_natCast (2:ℝ),← Real.rpow_add two_pos]
        congr 1
        ring
      _ ≤ (2:ℝ)^higmanExponent m :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (small_split_kernel_gap hm hr₁ hr he)
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hreal

/-- The earlier cumulative bounds pay for all complemented binary kernels
below the existing kernel-window cutoff. -/
theorem mul_sum_smallComplementedBinaryKernel_le_of_355_le {m M C L : ℕ} (hm : 355 ≤ m)
    (hM : M ≤ m-54+1) (hC : C ≤ 16) (hL : 864*L ≤ 2^(m/2))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) :
    L*(∑ n ∈ Ico 1 (2^m), gWith HasSmallComplementedBinaryKernel n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let A (n : ℕ) (i : Fin 54) := HasSplitBinaryOrders ((i:ℕ)+1) (n/2^((i:ℕ)+1))
  have hr (n : ℕ) : gWith HasSmallComplementedBinaryKernel n ≤ ∑ i, gWith (A n i) n := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G hG ⟨r,hr,N,Q,hN,hcard,hcomp⟩
    obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
    let : N.Normal := hN
    let i : Fin 54 := ⟨r-1,by omega⟩
    have hi : (i:ℕ)+1 = r := by dsimp [i]; omega
    have hprod : 2^r*Nat.card Q = n := hcard ▸ hcomp.card_mul_card.trans hG
    refine ⟨i,?_⟩
    change HasSplitBinaryOrders ((i:ℕ)+1) (n/2^((i:ℕ)+1)) G
    rw [hi]
    refine ⟨FiniteGrp.of N,hcard,FiniteGrp.of Q,?_,_,⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩
    change Nat.card Q = n/2^r
    rw [← hprod,Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
  have hbound (i : Fin 54) :
      (54*L)*(∑ n ∈ I, gWith (A n i) n) ≤ g (2^m) :=
    scaled_smallSplitKernel_sum_le hm (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
      hM hC (by omega) hp hpower
  have hsum := Nat.mul_le_mul_left (54*L) (sum_le_sum (s := I) (fun n _ => hr n))
  apply Nat.le_of_mul_le_mul_left (c := 54) _ (by decide)
  calc
    _ = (54*L)*(∑ n ∈ I, gWith HasSmallComplementedBinaryKernel n) := (Nat.mul_assoc ..).symm
    _ ≤ (54*L)*(∑ n ∈ I, ∑ i, gWith (A n i) n) := hsum
    _ = ∑ i, (54*L)*(∑ n ∈ I, gWith (A n i) n) := by rw [sum_comm,mul_sum]
    _ ≤ ∑ _ : Fin 54, g (2^m) := sum_le_sum (fun i _ => hbound i)
    _ = _ := by simp

theorem mul_sum_smallComplementedBinaryKernel_le_of_60054_le {m M C L : ℕ} (hm : 60054 ≤ m)
    (hM : M ≤ m-54+1) (hC : C ≤ 16) (hL : 864*L ≤ 2^(m/2))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) :
    L*(∑ n ∈ Ico 1 (2^m), gWith HasSmallComplementedBinaryKernel n) ≤ g (2^m) :=
  mul_sum_smallComplementedBinaryKernel_le_of_355_le (by omega) hM hC hL hp hpower

theorem mul_sum_smallComplementedBinaryKernel_le {m M C L : ℕ} (hm : 65536 ≤ m)
    (hM : M ≤ m-54+1) (hC : C ≤ 16) (hL : 864*L ≤ 2^(m/2))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) :
    L*(∑ n ∈ Ico 1 (2^m), gWith HasSmallComplementedBinaryKernel n) ≤ g (2^m) :=
  mul_sum_smallComplementedBinaryKernel_le_of_60054_le (by omega) hM hC hL hp hpower

end Erdos1160

/-- info: 'Erdos1160.mul_sum_smallComplementedBinaryKernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_smallComplementedBinaryKernel_le
