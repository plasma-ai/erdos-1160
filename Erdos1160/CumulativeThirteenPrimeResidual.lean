module

public import Erdos1160.CumulativeTwelve
public import Erdos1160.Order8192DisjointLower
import all Erdos1160.JointFiniteSeed
import all Erdos1160.JointFiniteSeedAfter1080
import Erdos1160.JointFiniteSeedAfter1512
import all Erdos1160.CumulativeElevenUpperHalfRegular
import all Erdos1160.CumulativeTwelveExpandedPrime
import all Erdos1160.CumulativeTwelveNonpowers

public section

open Finset

namespace Erdos1160

namespace SeedThirteen

@[expose] def upper : Finset ℕ := Ico 4097 8192

private def smallCofactor (q : ℕ) : Bool := decide (q < 1024 ∧ q ≠ 512)

def regularPrime (n : ℕ) : Option ℕ := chooseSylowPrime n smallCofactor

@[expose] def residual : Finset ℕ := upper.filter fun n => (regularPrime n).isNone

private theorem regular_count {n : ℕ} (hn : ¬(regularPrime n).isNone = true) :
    g n ≤ 48689719491468 := by
  cases he : regularPrime n with
  | none => simp [he] at hn
  | some p =>
    obtain ⟨ha, hcert⟩ := choose_sylow_prime_spec (show chooseSylowPrime n smallCofactor = some p from he)
    have ha' : n / p < 1024 ∧ n / p ≠ 512 := of_decide_eq_true ha
    have hq := g_le_exponent_ten_cap hcert.2.2.1 ha'.1 ha'.2
    exact (g_le_of_sylow_prime_certificate hcert).trans
      (Nat.mul_le_mul (show n / p ≤ 1023 by omega) hq)

private theorem uniform_sum_le {s : Finset ℕ} {f : ℕ → ℕ} {k cap : ℕ}
    (hcard : s.card ≤ cap) (h : ∀ n ∈ s, f n ≤ k) : ∑ n ∈ s, f n ≤ cap * k := by
  calc
    _ ≤ ∑ _n ∈ s, k := sum_le_sum h
    _ = s.card * k := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

theorem residual_subset_upper : residual ⊆ upper := filter_subset _ _

private theorem regular_sum : ∑ n ∈ upper \ residual, g n ≤ 199384401317561460 := by
  have hs : upper \ residual ⊆ upper := sdiff_subset
  have hc : (upper \ residual).card ≤ 4095 := (card_le_card hs).trans_eq (by
    change (Ico 4097 8192).card = 4095
    rw [Nat.card_Ico])
  refine (uniform_sum_le (k := 48689719491468) hc ?_).trans_eq (by decide)
  intro n hn
  apply regular_count
  intro h
  apply (mem_sdiff.mp hn).2
  exact mem_filter.mpr ⟨(mem_sdiff.mp hn).1, h⟩

private theorem upper_double : ∑ n ∈ cumulativeTwelveUpperOrders, g n ≤ ∑ n ∈ upper, g n := by
  refine sum_le_sum_of_injOn (fun n => 2 * n) (fun x _ y _ h => by
      change 2 * x = 2 * y at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h) ?_
    (fun n _ => g_le_g_two_mul n) (fun _ _ _ => Nat.zero_le _)
  rintro _ h
  obtain ⟨n, hn, rfl⟩ := mem_image.mp h
  obtain ⟨hl, hu⟩ := mem_Ico.mp (show n ∈ Ico 2049 4096 from hn)
  exact mem_Ico.mpr ⟨by omega, by omega⟩

private theorem lower_nonpowers :
    (∑ n ∈ Ico 1 2048 with oddPart n ≠ 1, g n) ≤ 1125947501876340 :=
  lower_nonpowers_le_of_subtotals cumulativeWithoutPredecessor_ten_le order1536_le_two_pow49
    (finite_seed_eleven_upper_le (finiteSeedEleven_sum_le_of_after1080 finiteSeedElevenAfter1080_sum_le))

private theorem three_set_bound {s a b u : Finset ℕ} {f : ℕ → ℕ} {cap : ℕ}
    (hs : s ⊆ (a ∪ b) ∪ u) (hab : Disjoint a b) (hdu : Disjoint (a ∪ b) u)
    (ha : ∑ n ∈ a, f n ≤ cap) (hb : ∑ n ∈ b, f n ≤ ∑ n ∈ u, f n) :
    ∑ n ∈ s, f n ≤ cap + 2 * ∑ n ∈ u, f n := by
  have h := sum_le_sum_of_subset (f := f) hs
  rw [sum_union hdu, sum_union hab] at h
  omega

private theorem nonpower_subtotal :
    (∑ n ∈ Ico 1 (2 ^ 13) with oddPart n ≠ 1, g n) ≤ 1125947501876340 + 2 * ∑ n ∈ upper, g n := by
  let S := (Ico 1 2048).filter fun n => oddPart n ≠ 1
  let M := cumulativeTwelveUpperOrders
  have hm : (Ico 1 (2 ^ 13)).filter (fun n => oddPart n ≠ 1) ⊆ (S ∪ M) ∪ upper := by
    intro n hn
    obtain ⟨hn, hpow⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    have h₂ : n ≠ 2048 := by
      rintro rfl
      exact hpow (oddPart_two_pow 11)
    have h₄ : n ≠ 4096 := by
      rintro rfl
      exact hpow (oddPart_two_pow 12)
    by_cases h : n < 2048
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, h⟩, hpow⟩))
    by_cases h' : n < 4096
    · exact mem_union_left _ (mem_union_right _ (show n ∈ Ico 2049 4096 from mem_Ico.mpr ⟨by omega, h'⟩))
    · exact mem_union_right _ (show n ∈ Ico 4097 8192 from mem_Ico.mpr ⟨by omega, hu⟩)
  have hdisj : Disjoint S M := by
    refine disjoint_left.mpr fun n hn hM => ?_
    have h := (mem_Ico.mp (mem_filter.mp hn).1).2
    have h' := (mem_Ico.mp (show n ∈ Ico 2049 4096 from hM)).1
    omega
  have hd : Disjoint (S ∪ M) upper := by
    refine disjoint_left.mpr fun n hn hU => ?_
    have h := (mem_Ico.mp (show n ∈ Ico 4097 8192 from hU)).1
    rcases mem_union.mp hn with hs | hm
    · have h' := (mem_Ico.mp (mem_filter.mp hs).1).2
      omega
    · have h' := (mem_Ico.mp (show n ∈ Ico 2049 4096 from hm)).2
      omega
  exact three_set_bound hm hdisj hd lower_nonpowers upper_double

private theorem partition_cap {s t : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ} (hs : t ⊆ s)
    (ha : ∑ n ∈ s \ t, f n ≤ a) (hb : ∑ n ∈ t, f n ≤ b) : ∑ n ∈ s, f n ≤ a + b :=
  (sum_sdiff hs (f := f)).symm.trans_le (Nat.add_le_add ha hb)

private theorem budget_lt {u v w gap : ℕ}
    (hu : u ≤ 199384401317561460 + 9626303488418783419313522042)
    (hv : v ≤ 1125947501876340 + 2 * u) (hw : 2 * w ≤ 2 + 3 * v)
    (hg : 28878910465856192383146065018 < gap) : w < gap := by omega

/-- Only upper-half orders outside the normal-prime cofactor cover remain. -/
theorem finiteCumulative_fourteen_of_residual
    (h : ∑ n ∈ residual, g n ≤ 9626303488418783419313522042) : FiniteCumulative 14 := by
  have he := budget_lt (partition_cap residual_subset_upper regular_sum h)
    nonpower_subtotal (two_mul_cumulativeWithoutPredecessor_le_nonpower (m := 13) (by decide))
    Higman.g_order8192_disjoint_gap_gt
  intro m hlow hhigh
  by_cases hm : m = 13
  · subst m
    exact cumulative_lt_of_without_predecessor_lt (by decide) he
  · exact finiteCumulative_thirteen m hlow (by omega)

end SeedThirteen

end Erdos1160
