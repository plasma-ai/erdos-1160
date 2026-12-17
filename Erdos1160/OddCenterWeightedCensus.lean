module

public import Erdos1160.BinaryCoreMixedActionCensus
public import Erdos1160.BinaryCoreCentralizerLiftCost
public import Erdos1160.AbelianProductCount
import Erdos1160.ElementaryOddKernelQuotientCount
import Erdos1160.RestrictedKernelCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.GroupExtensionCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Counting odd abelian extensions of an image with two faithful actions -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The normalized section bound or a coprime-index Sylow restriction fits the fixed extension allowance. -/
def HasAffordableAbelianFiber (k r f : ℕ) (T : FiniteGrp.{0}) : Prop :=
  k ^ (r * (Nat.card T - 1) + (Nat.card T - 1) ^ 2) ≤ f ∨
    ∃ p u : ℕ, p.Prime ∧ ∃ P : Subgroup T, Nat.card P = p ^ u ∧ k.Coprime P.index ∧
      k ^ (r * Group.rank T + (u + 1).choose 2) ≤ f

/-- One kernel order, image order, matrix allowance and fibre allowance. -/
def HasOddCenterProfile (a k v c f : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ IsAbelian N ∧
    ∃ T : FiniteGrp.{0}, Nat.card T = v ∧
      (HasBudgetedBinaryProduct a c T ∧ HasAffordableAbelianFiber k (Group.rank N) f T) ∧
      Nonempty (GroupExtension N D T)

theorem gWith_oddCenterProfile_le (a k v c f : ℕ) :
    gWith (HasOddCenterProfile a k v c f) (k * v) ≤
      gWith IsAbelian k * (2 ^ (a + c) * f) := by
  let R (N : FiniteGrp.{0}) (T : FiniteGrp.{0}) :=
    HasBudgetedBinaryProduct a c T ∧ HasAffordableAbelianFiber k (Group.rank N) f T
  let F (N D : FiniteGrp.{0}) :=
    ∃ T : FiniteGrp.{0}, Nat.card T = v ∧ R N T ∧ Nonempty (GroupExtension N D T)
  apply gWith_by_restricted_kernel_le IsAbelian F
  · rintro N N' D e ⟨T,hT,⟨hc,hf⟩,⟨S⟩⟩
    exact ⟨T,hT,⟨hc, by simpa only [Group.rank_congr e] using hf⟩,⟨changeKernel e S⟩⟩
  · intro N hN hab
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := hab }
    have hQ : gWith (R N) v ≤ 2 ^ (a + c) :=
      (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans (gWith_budgeted_binary_product_le a c v)
    apply (gWith_fixedKernel_by_restricted_quotient_le N (R N) v (k * v) f ?_).trans
      (Nat.mul_le_mul_right _ hQ)
    rintro T hT ⟨_,hraw | ⟨p,u,hp,P,hP,hcop,hcap⟩⟩
    · have h := gWith_extension_le N T
      rw [hN,hT] at h
      have hAut := card_mulAut_le_card_pow_rank N
      rw [hN] at hAut
      rw [hT,pow_add,pow_mul] at hraw
      exact h.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAut _)).trans hraw)
    · let : Fact p.Prime := ⟨hp⟩
      have h := gWith_abelian_kernel_extension_le_rank_and_sylow N T P hP (by rwa [hN])
      rw [hN,hT] at h
      exact h.trans hcap

/-- The kernel order divides the ambient odd part and the matrix code uses at most the row allowance. -/
def HasOddCenterAllowance (a q b : ℕ) (F : ℕ → ℕ → ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ k ∈ q.divisors, ∃ c ≤ b, HasOddCenterProfile a k (Nat.card D / k) c (F k c) D

/-- Kernel classes, image classes, and actual Sylow fibres are charged together. -/
theorem gWith_oddCenterAllowance_le {a q b n : ℕ} (F : ℕ → ℕ → ℕ) (hq : q ∣ n) :
    gWith (HasOddCenterAllowance a q b F) n ≤
      2 ^ a * ∑ k ∈ q.divisors, gWith IsAbelian k * ∑ c ∈ range (b+1), 2 ^ c * F k c := by
  classical
  let C (i : q.divisors × Fin (b + 1)) := HasOddCenterProfile a i.1.val (n / i.1.val) i.2.val (F i.1.val i.2.val)
  have hcov : gWith (HasOddCenterAllowance a q b F) n ≤ ∑ i, gWith (C i) n := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro D hD ⟨k,hk,c,hc,h⟩
    refine ⟨(⟨k,hk⟩,⟨c,by omega⟩),?_⟩
    simpa only [C,hD] using h
  have hcell (k : q.divisors) (c : Fin (b+1)) : gWith (C (k,c)) n ≤
      gWith IsAbelian k.val * (2 ^ (a + c.val) * F k.val c.val) := by
    have he := Nat.mul_div_cancel' ((Nat.mem_divisors.mp k.property).1.trans hq)
    have h := gWith_oddCenterProfile_le a k.val (n / k.val) c.val (F k.val c.val)
    rw [he] at h
    exact h
  apply hcov.trans
  rw [Fintype.sum_prod_type,← sum_attach q.divisors]
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  calc
    _ ≤ ∑ c : Fin (b+1), gWith IsAbelian k.val * (2 ^ (a + c.val) * F k.val c.val) :=
      sum_le_sum (fun c _ => hcell k c)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun c => 2 ^ c * F k.val c) (b+1)]
      simp only [mul_sum, pow_add]
      apply sum_congr rfl
      intro c _
      ac_rfl

/-- Equal shares for each divisor and matrix allowance give a uniform explicit fibre cap. -/
def oddCenterFiberAllowance (q b k c : ℕ) : ℕ :=
  2 ^ b / (q.divisors.card * (b+1) * k ^ 2 * 2 ^ c)

theorem sum_oddCenterFiberAllowance_le (q b : ℕ) :
    (∑ k ∈ q.divisors, gWith IsAbelian k * ∑ c ∈ range (b+1), 2 ^ c * oddCenterFiberAllowance q b k c) ≤ 2 ^ b := by
  classical
  by_cases hq : q = 0
  · simp [hq]
  let w := q.divisors.card * (b+1)
  have hw : 0 < w := Nat.mul_pos (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hq⟩⟩) (by omega)
  have hcell (k c : ℕ) : gWith IsAbelian k * (2 ^ c * oddCenterFiberAllowance q b k c) ≤ 2 ^ b / w := by
    apply (Nat.le_div_iff_mul_le hw).mpr
    calc
      _ ≤ (k ^ 2 * (2 ^ c * oddCenterFiberAllowance q b k c)) * w :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (gWith_abelian_le_sq k))
      _ = oddCenterFiberAllowance q b k c * (w * k ^ 2 * 2 ^ c) := by ac_rfl
      _ ≤ 2 ^ b := Nat.div_mul_le_self ..
  calc
    _ = ∑ k ∈ q.divisors, ∑ c ∈ range (b+1), gWith IsAbelian k * (2 ^ c * oddCenterFiberAllowance q b k c) := by
      simp only [mul_sum]
    _ ≤ ∑ _ ∈ q.divisors, ∑ _ ∈ range (b+1), 2 ^ b / w :=
      sum_le_sum fun k _ => sum_le_sum fun c _ => hcell k c
    _ = (2 ^ b / w) * w := by simp [w]; ring
    _ ≤ _ := Nat.div_mul_le_self ..

end Erdos1160

/-- info: 'Erdos1160.gWith_oddCenterAllowance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_oddCenterAllowance_le
