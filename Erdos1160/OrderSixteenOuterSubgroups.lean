module

public import Erdos1160.OrderSixteenOuterModelBounds
public import Erdos1160.OrderSixteenOuterSpanData
import all Erdos1160.OrderSixteenOuterModelBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Elementary outer subgroup charts for the nonabelian order-sixteen models
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace Erdos1160

open Subgroup

namespace OrderSixteenOuterData

abbrev Inner (i : Fin 9) := (MulAut.conj : OrderSixteenNonabelianModel i →* _).range

abbrev Outer (i : Fin 9) := MulAut (OrderSixteenNonabelianModel i) ⧸ Inner i

/-- Quotient map from automorphisms to outer automorphisms of the model. -/
abbrev outerQuotient (i : Fin 9) := QuotientGroup.mk' (Inner i)

private def value (i : Fin 9) (n : ℕ) : Outer i := outerQuotient i (involutiveRep i (slot i n))

private theorem slot_val (i : Fin 9) (r : Rep i) : slot i r.val = r := by
  unfold slot
  rw [dite_eq_left r.isLt]

private theorem slot_coe (i : Fin 9) {n : ℕ}
    (h : n < orderSixteenInvolutiveOuterCount i) : (slot i n).val = n := by
  unfold slot
  rw [dite_eq_left h]

private theorem value_zero (i : Fin 9) : value i 0 = 1 := by
  have he : involutiveRep i (slot i 0) = 1 := MulEquiv.ext (perm_zero i)
  rw [value, he, map_one]

private theorem eq_quotient_iff (i : Fin 9) (f g : MulAut (OrderSixteenNonabelianModel i)) :
    outerQuotient i f = outerQuotient i g ↔ ∃ n : Label, rel i n f g := by
  rw [eq_comm]
  change (QuotientGroup.mk g : Outer i) = QuotientGroup.mk f ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (rel_iff i n f g).mpr (by rw [hn, div_mul_cancel])⟩
  · rintro ⟨n, hn⟩
    have h := (rel_iff i n f g).mp hn
    exact ⟨n, by rw [← h, mul_div_cancel_right]⟩

private theorem value_product (i : Fin 9) [SortedOuterCertificate i] {p s : ℕ}
    (hp : p < orderSixteenInvolutiveOuterCount i) (hs : s < orderSixteenInvolutiveOuterCount i)
    (hps : productCode i p s < orderSixteenInvolutiveOuterCount i) :
    value i (productCode i p s) = value i p * value i s := by
  let a := involutiveRep i (slot i p)
  let b := involutiveRep i (slot i s)
  let c := involutiveRep i (slot i (productCode i p s))
  have hc := product_check i (slot i p) (slot i s)
  simp only [verifiedProduct, slot_coe i hp, slot_coe i hs, ite_eq_left hps] at hc
  have he : outerQuotient i (a * b) = outerQuotient i c :=
    (eq_quotient_iff i (a * b) c).mpr hc
  exact he.symm.trans (map_mul (outerQuotient i) a b)

private theorem product_lt_of_commute (i : Fin 9) [SortedOuterCertificate i] {p s : ℕ}
    (hp : p < orderSixteenInvolutiveOuterCount i) (hs : s < orderSixteenInvolutiveOuterCount i)
    (hcomm : Commute (value i p) (value i s)) :
    productCode i p s < orderSixteenInvolutiveOuterCount i := by
  let a := involutiveRep i (slot i p)
  let b := involutiveRep i (slot i s)
  by_contra hn
  have hc := product_check i (slot i p) (slot i s)
  simp only [verifiedProduct, slot_coe i hp, slot_coe i hs, ite_eq_right hn] at hc
  have he : outerQuotient i (b * a) = outerQuotient i (a * b) :=
    (map_mul (outerQuotient i) b a).trans
      (hcomm.eq.symm.trans (map_mul (outerQuotient i) a b).symm)
  exact hc ((eq_quotient_iff i (b * a) (a * b)).mp he)

private theorem valid_of_commuting (i : Fin 9) [SortedOuterCertificate i] (p s t : Rep i)
    (hps : Commute (value i p.val) (value i s.val))
    (hpt : Commute (value i p.val) (value i t.val))
    (hst : Commute (value i s.val) (value i t.val)) : valid i p.val s.val t.val := by
  have h₀ := inv_count_pos i
  have h₁ := p.isLt
  have h₂ := s.isLt
  have h₃ := t.isLt
  have h₄ := product_lt_of_commute i h₁ h₂ hps
  have h₅ := product_lt_of_commute i h₁ h₃ hpt
  have h₆ := product_lt_of_commute i h₂ h₃ hst
  have h₇ := product_lt_of_commute i h₄ h₃ (by
    rw [value_product i h₁ h₂ h₄]
    exact Commute.mul_left hpt hst)
  intro j
  fin_cases j <;> assumption

private theorem value_span_mem (i : Fin 9) [SortedOuterCertificate i] (p s t : ℕ) (hv : valid i p s t)
    (H : Subgroup (Outer i)) (hp : value i p ∈ H) (hs : value i s ∈ H) (ht : value i t ∈ H) :
    ∀ j : Fin 8, value i (spanCode i p s t j) ∈ H := by
  have h₀ : value i 0 ∈ H := by rw [value_zero]; exact H.one_mem
  have h₄ : value i (productCode i p s) ∈ H :=
    (value_product i (hv 1) (hv 2) (hv 4)).symm ▸ H.mul_mem hp hs
  have h₅ : value i (productCode i p t) ∈ H :=
    (value_product i (hv 1) (hv 3) (hv 5)).symm ▸ H.mul_mem hp ht
  have h₆ : value i (productCode i s t) ∈ H :=
    (value_product i (hv 2) (hv 3) (hv 6)).symm ▸ H.mul_mem hs ht
  have h₇ : value i (productCode i (productCode i p s) t) ∈ H :=
    (value_product i (hv 4) (hv 3) (hv 7)).symm ▸ H.mul_mem h₄ ht
  intro j
  fin_cases j <;> assumption

/-- The automorphism lifts of the three generators in a table chart. -/
def chartRep (i : Fin 9) (a : Chart i) (j : Fin 3) : MulAut (OrderSixteenNonabelianModel i) :=
  involutiveRep i (slot i (chartCode i a j))

private theorem outer_sorted_triple_chart_cover (i : Fin 9) [SortedOuterCertificate i]
    (v : Fin 3 → Outer i) (r : Fin 3 → Rep i) (hr : ∀ j, value i (r j).val = v j)
    (hord : Monotone (fun j => (r j).val)) (hcomm : ∀ j k, Commute (v j) (v k)) :
    ∃ a : Chart i, closure (Set.range v) =
      closure (Set.range (fun j : Fin 3 => outerQuotient i (chartRep i a j))) := by
  have hv : valid i (r 0).val (r 1).val (r 2).val :=
    valid_of_commuting i (r 0) (r 1) (r 2) (by rw [hr, hr]; exact hcomm 0 1)
      (by rw [hr, hr]; exact hcomm 0 2) (by rw [hr, hr]; exact hcomm 1 2)
  have hnorm := charts_cover i (r 0) (r 1) (r 2)
    (hord (by decide : (0 : Fin 3) ≤ 1)) (hord (by decide : (1 : Fin 3) ≤ 2)) hv
  unfold verifiedChart at hnorm
  dsimp only at hnorm
  split at hnorm
  · rename_i ha
    let a : Chart i := ⟨reduceCode i (r 0).val (r 1).val (r 2).val, ha⟩
    have hbase : ![(r 0).val,(r 1).val,(r 2).val] = fun j => (r j).val := by
      funext j
      fin_cases j <;> rfl
    change (∀ j : Fin 3, ∃ k : Fin 8, (![(r 0).val,(r 1).val,(r 2).val] : Fin 3 → ℕ) j =
      spanCode i (chartCode i a 0) (chartCode i a 1) (chartCode i a 2) k) ∧
      (∀ j : Fin 3, ∃ k : Fin 8, chartCode i a j =
        spanCode i (r 0).val (r 1).val (r 2).val k) at hnorm
    rw [hbase] at hnorm
    refine ⟨a, le_antisymm ((closure_le _).mpr ?_) ((closure_le _).mpr ?_)⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hnorm.1 j
      dsimp only at hk
      rw [← hr j, hk]
      let w (u : Fin 3) := outerQuotient i (chartRep i a u)
      have hgen (u : Fin 3) : value i (chartCode i a u) ∈ closure (Set.range w) :=
        subset_closure (Set.mem_range_self u)
      exact value_span_mem i _ _ _ (charts_valid i a) _ (hgen 0) (hgen 1) (hgen 2) k
    · rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hnorm.2 j
      change value i (chartCode i a j) ∈ closure (Set.range v)
      rw [hk]
      exact value_span_mem i _ _ _ hv _ (by rw [hr 0]; exact subset_closure ⟨0, rfl⟩)
        (by rw [hr 1]; exact subset_closure ⟨1, rfl⟩) (by rw [hr 2]; exact subset_closure ⟨2, rfl⟩) k
  · exact False.elim hnorm

/-- Every commuting involutive triple generates the same outer subgroup as a listed chart. -/
theorem outer_triple_chart_cover (i : Fin 9) [SortedOuterCertificate i] (v : Fin 3 → Outer i)
    (hsq : ∀ j, v j ^ 2 = 1) (hcomm : ∀ j k, Commute (v j) (v k)) :
    ∃ a : Chart i, closure (Set.range v) =
      closure (Set.range (fun j : Fin 3 => outerQuotient i (chartRep i a j))) := by
  have hex (j : Fin 3) : ∃ r : Rep i, value i r.val = v j := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (Inner i) (v j)
    have hg₂ : g ^ 2 ∈ Inner i := by
      apply (QuotientGroup.eq_one_iff _).mp
      change outerQuotient i (g ^ 2) = 1
      rw [map_pow, hg, hsq]
    obtain ⟨r, hr⟩ := involutiveRep_cover i g hg₂
    have hmem : involutiveRep i r / g ∈ Inner i := by rwa [div_eq_mul_inv]
    have he : outerQuotient i (involutiveRep i r) = outerQuotient i g :=
      QuotientGroup.eq_iff_div_mem.mpr hmem
    refine ⟨r, ?_⟩
    rw [value, slot_val]
    exact he.trans hg
  choose r hr using hex
  let σ := Tuple.sort (fun j => (r j).val)
  have hmono : Monotone (fun j => ((r ∘ σ) j).val) := Tuple.monotone_sort (fun j => (r j).val)
  obtain ⟨a, ha⟩ := outer_sorted_triple_chart_cover i (v ∘ σ) (r ∘ σ)
    (fun j => hr (σ j)) hmono (fun j k => hcomm (σ j) (σ k))
  rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ] at ha
  exact ⟨a, ha⟩

end OrderSixteenOuterData

/-- Summing the center-coordinate budgets over the elementary outer subgroup charts. -/
theorem order_sixteen_nonabelian_outer_subgroup_budget :
    (∑ i : Fin 9, orderSixteenElementaryOuterCount i * orderSixteenNonabelianCenterCount i ^ 15) ≤
      2 ^ 37 := by
  decide +kernel

end Erdos1160
