module

public import Erdos1160.NormalThreeRankCount
public import Erdos1160.Order512CentralFrattiniWeighted
public import Erdos1160.Order1536RankSixResidualBudget
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order1536NoncentralFrattiniReduction
import Erdos1160.Order1536NoncentralRankSeven

/-!
# The normal Sylow-three count at order 1536

The normal Sylow-three groups use binary characters of order-512
complements. The central Frattini contribution is evaluated separately.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private theorem sum_order512_rank_strata_le (K : FiniteGrp.{0} → Prop) :
    ∑ d : Fin 10, gWith (fun P => K P ∧ Group.rank P = d.val) 512 ≤ gWith K 512 := by
  let B := classesWith K 512
  let F (d : Fin 10) := classesWith (fun P => K P ∧ Group.rank P = d.val) 512
  let : Finite B := (classesWith_finite K 512).to_subtype
  let : ∀ d : Fin 10, Finite (F d) := fun d =>
    (classesWith_finite (fun P => K P ∧ Group.rank P = d.val) 512).to_subtype
  let enc (d : Fin 10) (s : F d) : B :=
    ⟨s.val, by
      obtain ⟨P, ⟨hP, hK, _⟩, hcls⟩ := s.property
      exact ⟨P, ⟨hP, hK⟩, hcls⟩⟩
  let f (q : Σ d : Fin 10, F d) := enc q.1 q.2
  have hinj : Function.Injective f := by
    rintro ⟨d, s⟩ ⟨e, t⟩ h
    have hc : s.val = t.val := congrArg Subtype.val h
    obtain ⟨P, ⟨_, _, hd⟩, hP⟩ := s.property
    obtain ⟨Q, ⟨_, _, he⟩, hQ⟩ := t.property
    obtain ⟨u⟩ := (cls_eq_iff P Q).mp (hP.trans (hc.trans hQ.symm))
    have hde : d = e := Fin.ext (hd.symm.trans ((Group.rank_congr u).trans he))
    subst e
    congr 1
    exact Subtype.ext hc
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sigma] at h
  simpa only [F, B, gWith, Nat.card_coe_set_eq] using h

private theorem order512_rank_classes_le_central_add_noncentral (d : Fin 10) :
    gWith (fun P => Group.rank P = d.val) 512 ≤
      gWith (fun P => Group.rank P = d.val ∧ frattini P ≤ center P) 512 +
      gWith (fun P => Group.rank P = d.val ∧ ¬ frattini P ≤ center P) 512 := by
  classical
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun P => Group.rank P = d.val ∧ frattini P ≤ center P,
      fun P => Group.rank P = d.val ∧ ¬ frattini P ≤ center P]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 512) (P := fun P => Group.rank P = d.val) (by
    intro P _ hr
    by_cases hΦ : frattini P ≤ center P
    · exact ⟨0, hr, hΦ⟩
    · exact ⟨1, hr, hΦ⟩)
  rw [Fin.sum_univ_two] at h
  exact h

private theorem order512_noncentral_frattini_middle_rank (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hn : ¬ frattini P ≤ center P) :
    2 ≤ Group.rank P ∧ Group.rank P ≤ 7 := by
  constructor
  · by_contra! h
    exact hn (order512_low_rank_central_frattini P hP (by omega))
  · by_contra! h
    exact hn (order512_high_rank_central_frattini P hP h)

/-- The kernel count at generator rank seven, before weighting its
extensions by the order-three automorphism classes. -/
theorem order512_rank_seven_noncentral_frattini_classes_le :
    gWith RankSevenNoncentralFrattini 512 ≤ 2 ^ 35 := by
  have h : gWith RankSevenNoncentralFrattini 512 ≤ 2 * 2 ^ 34 := by
    apply order512_rank_seven_noncentral_frattini_le_of_chart_bound
    intro N _ _ hN α hα
    exact gWith_coupled_single_active_seven_lifts_le _ _ hN α hα rankSevenBinaryQuotient_square
      (fun _ _ hp => hp)
  exact h

private theorem order512_noncentral_rank_weighted_sum_le (A B : ℕ)
    (hA : gWith RankFiveOrLowerNoncentralFrattini 512 ≤ A)
    (hB : gWith RankSixNoncentralFrattini 512 ≤ B) :
    ∑ d : Fin 10, 2 ^ d.val *
      gWith (fun P => Group.rank P = d.val ∧ ¬ frattini P ≤ center P) 512 ≤
        32 * A + 64 * B + 2 ^ 42 := by
  classical
  let L (d : Fin 10) := gWith (fun P => RankFiveOrLowerNoncentralFrattini P ∧
    Group.rank P = d.val) 512
  let S (d : Fin 10) := if d = 6 then 64 * B else 0
  let T (d : Fin 10) := if d = 7 then 2 ^ 42 else 0
  have hpoint (d : Fin 10) : 2 ^ d.val *
      gWith (fun P => Group.rank P = d.val ∧ ¬ frattini P ≤ center P) 512 ≤
        32 * L d + S d + T d := by
    by_cases hd₆ : d = 6
    · subst d
      have h := Nat.mul_le_mul_left 64 hB
      exact h.trans (by simp [S, T])
    by_cases hd₇ : d = 7
    · subst d
      have h : 128 * gWith RankSevenNoncentralFrattini 512 ≤ 2 ^ 42 :=
        Nat.mul_le_mul_left 128 order512_rank_seven_noncentral_frattini_classes_le
      exact h.trans (by simp [S, T])
    by_cases hd₅ : d.val ≤ 5
    · have h : gWith (fun P => Group.rank P = d.val ∧ ¬ frattini P ≤ center P) 512 ≤ L d := by
        apply Higman.gWith_le_of_order_cover
        rintro P hP ⟨hdP, hn⟩
        have hr := order512_noncentral_frattini_middle_rank P hP hn
        exact ⟨⟨hr.1, hdP ▸ hd₅, hn⟩, hdP⟩
      have hd : 2 ^ d.val ≤ 32 := Nat.pow_le_pow_right (by decide) hd₅
      exact (Nat.mul_le_mul hd h).trans (by simp [S, T, hd₆, hd₇])
    · have hz : gWith (fun P => Group.rank P = d.val ∧ ¬ frattini P ≤ center P) 512 = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine le_trans (Higman.gWith_le_of_order_cover (Q := fun _ => False) ?_) ?_
        · rintro P hP ⟨hdP, hn⟩
          have hr := order512_noncentral_frattini_middle_rank P hP hn
          have h₆ : d.val ≠ 6 := fun h => hd₆ (Fin.ext h)
          have h₇ : d.val ≠ 7 := fun h => hd₇ (Fin.ext h)
          omega
        · simp [gWith]
      simp [hz]
  calc
    _ ≤ ∑ d : Fin 10, (32 * L d + S d + T d) := sum_le_sum fun d _ => hpoint d
    _ = 32 * (∑ d : Fin 10, L d) + 64 * B + 2 ^ 42 := by
      simp only [sum_add_distrib, mul_sum, S, T, sum_ite_eq', mem_univ, ite_eq_left True.intro]
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 32
      ((sum_order512_rank_strata_le _).trans hA)) _) _

/-- The normal Sylow-three count reduces to unweighted kernel counts at
ranks two through six. All other complement classes have a fixed bound. -/
theorem order1536_normal_three_le_of_noncentral_kernel_bounds (A B : ℕ)
    (hA : gWith RankFiveOrLowerNoncentralFrattini 512 ≤ A)
    (hB : gWith RankSixNoncentralFrattini 512 ≤ B) :
    gWith HasNormalThree 1536 ≤ 18040721903953 + 32 * A + 64 * B := by
  refine (normal_three_two_power_classes_le_sum_rank 9).trans ?_
  calc
    _ ≤ ∑ d : Fin 10, (2 ^ d.val *
      gWith (fun P => Group.rank P = d.val ∧ frattini P ≤ center P) 512 +
        2 ^ d.val * gWith (fun P => Group.rank P = d.val ∧ ¬ frattini P ≤ center P) 512) :=
      sum_le_sum fun d _ => by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (order512_rank_classes_le_central_add_noncentral d)
    _ ≤ 13642675392849 + (32 * A + 64 * B + 2 ^ 42) := by
      rw [sum_add_distrib]
      exact Nat.add_le_add order512_central_frattini_rank_weighted_sum_le
        (order512_noncentral_rank_weighted_sum_le A B hA hB)
    _ = _ := by omega

end Erdos1160

/-- info: 'Erdos1160.order1536_normal_three_le_of_noncentral_kernel_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_normal_three_le_of_noncentral_kernel_bounds
