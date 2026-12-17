module

public import Erdos1160.RankFivePointwiseRotationCount
import all Erdos1160.RankFivePointwiseRotationCount
import Erdos1160.LangSeedSwaps
import Mathlib.Tactic.FinCases

/-!
# Marking a rank-five chart with two Lang orbits

The pointwise kernel action equates the squares in each orbit and rotates
the seed swaps without changing their kernel coefficients.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

private theorem pointwiseQuotient_square (q : RankFivePointwiseQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • q.toAdd) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem pointwise_lift_square {N E : Type*} [Group N] [Group E]
    (S : GroupExtension N E RankFivePointwiseQuotient) (x : E) :
    ∃ q : N, x ^ 2 = S.inl q := by
  have hx : x ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x ^ 2) = 1
    rw [map_pow, pointwiseQuotient_square]
  obtain ⟨q, hq⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  exact ⟨q, hq.symm⟩

private theorem pointwise_lift_swap {N E : Type*} [Group N] [Group E]
    (S : GroupExtension N E RankFivePointwiseQuotient) (u v : E) :
    ∃ b : N, v * u = S.inl b * (u * v) := by
  have hk : v * u * (u * v)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (v * u * (u * v)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom v) (S.rightHom u), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem pointwise_lift_conj_eq_one {N E : Type*} [Group N] [Group E]
    (S : GroupExtension N E RankFivePointwiseQuotient) (x : E)
    (h : ∀ n : N, Commute x (S.inl n)) : S.conjAct x = 1 := by
  apply MulEquiv.ext
  intro n
  apply S.inl_injective
  change S.inl (S.conjAct x n) = S.inl n
  rw [S.inl_conjAct_comm, (h n).eq, mul_assoc, mul_inv_cancel, mul_one]

private theorem pointwise_pair_swap {N E : Type*} [Group N] [Group E]
    (S : GroupExtension N E RankFivePointwiseQuotient) (a : MulAut E) (x : E) (q : N)
    (hpoint : ∀ n : N, a (S.inl n) = S.inl n)
    (hsq : x ^ 2 = S.inl q) (hnorm : x * a x * a (a x) = 1)
    (hcomm : ∀ n : N, Commute x (S.inl n)) :
    a x * x = S.inl (q⁻¹ ^ 3) * (x * a x) := by
  have hz : (a x) ^ 2 = S.inl q := by rw [← map_pow, hsq, hpoint]
  have hw : (a (a x)) ^ 2 = S.inl q := by rw [← map_pow, hz, hpoint]
  have hn : a (a x) = (x * a x)⁻¹ := eq_inv_of_mul_eq_one_right hnorm
  obtain ⟨d, hd⟩ := pointwise_lift_swap S x (a x)
  have he := lang_pair_swap_eq hsq hz (hn ▸ hw) hd (hcomm d)
  rw [map_pow, map_inv, ← he]
  exact hd

/-- One fixed lift and two norm-one rotation orbits give a pointwise
rank-five chart when the moving lifts commute with the kernel and fixed lift. -/
theorem rank_five_pointwise_rotation_chart_of_lifts {N : Type} [Group N] (E : FiniteGrp.{0})
    (S : GroupExtension N E RankFivePointwiseQuotient) (a : MulAut E) (f u v : E)
    (hpoint : ∀ n : N, a (S.inl n) = S.inl n)
    (hu : ∀ n : N, Commute u (S.inl n) ∧ Commute (a u) (S.inl n))
    (hv : ∀ n : N, Commute v (S.inl n) ∧ Commute (a v) (S.inl n))
    (hfu : Commute f u ∧ Commute f (a u))
    (hfv : Commute f v ∧ Commute f (a v))
    (hunorm : u * a u * a (a u) = 1) (hvnorm : v * a v * a (a v) = 1)
    (hbij : Function.Bijective (elementaryExtensionWord S ![f, u, a u, v, a v])) :
    RankFivePointwiseRotationChart N E := by
  obtain ⟨qf, hqf⟩ := pointwise_lift_square S f
  obtain ⟨qu, hqu⟩ := pointwise_lift_square S u
  obtain ⟨qv, hqv⟩ := pointwise_lift_square S v
  obtain ⟨b, h1⟩ := pointwise_lift_swap S u v
  obtain ⟨c, h2⟩ := pointwise_lift_swap S u (a v)
  have h3 : a v * a u = S.inl b * (a u * a v) := by
    simpa only [map_mul, hpoint] using congrArg a h1
  have h4 : (v * a v)⁻¹ * a u = S.inl c * (a u * (v * a v)⁻¹) := by
    have h := congrArg a h2
    simp only [map_mul, hpoint] at h
    rwa [eq_inv_of_mul_eq_one_right hvnorm] at h
  have hcross : v * a u = S.inl (b⁻¹ * c⁻¹) * (a u * v) := by
    have hcy : Commute (v * a v) (S.inl c) := (hv c).1.mul_left (hv c).2
    simpa only [map_mul, map_inv] using lang_cross_swap_eq h3 h4 (hv b).1 hcy
  let d : RankFivePointwiseData N := (S.conjAct f, ![qf, qu, qv], ![b, c])
  refine ⟨S, ![f, u, a u, v, a v], d, hbij, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · rfl
    · exact pointwise_lift_conj_eq_one S u (fun n => (hu n).1)
    · exact pointwise_lift_conj_eq_one S (a u) (fun n => (hu n).2)
    · exact pointwise_lift_conj_eq_one S v (fun n => (hv n).1)
    · exact pointwise_lift_conj_eq_one S (a v) (fun n => (hv n).2)
  · intro i
    have hau : (a u) ^ 2 = S.inl qu := by rw [← map_pow, hqu, hpoint]
    have hav : (a v) ^ 2 = S.inl qv := by rw [← map_pow, hqv, hpoint]
    fin_cases i
    · exact hqf
    · exact hqu
    · exact hau
    · exact hqv
    · exact hav
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · simpa [pointwiseChartSwap] using hfu.1.symm.eq
    · simpa [pointwiseChartSwap] using hfu.2.symm.eq
    · simpa [pointwiseChartSwap] using hfv.1.symm.eq
    · simpa [pointwiseChartSwap] using hfv.2.symm.eq
    · exact pointwise_pair_swap S a u qu hpoint hqu hunorm (fun n => (hu n).1)
    · exact h1
    · exact h2
    · exact hcross
    · exact h3
    · exact pointwise_pair_swap S a v qv hpoint hqv hvnorm (fun n => (hv n).1)

end Erdos1160

/-- info: 'Erdos1160.rank_five_pointwise_rotation_chart_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_five_pointwise_rotation_chart_of_lifts
