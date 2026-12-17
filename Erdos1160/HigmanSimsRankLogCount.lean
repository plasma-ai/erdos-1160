module

public import Erdos1160.HigmanSimsEightWedgeUnion
import all Erdos1160.HigmanSimsLogProfileBudget
import all Erdos1160.HigmanSimsParityRankUnion
import all Erdos1160.HigmanSimsOuterProfile
import all Erdos1160.RefinedBounds

/-! # Sum the ordinary chart counts with the actual generating rank -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Reserving profile indices at their actual generating rank leaves this digit budget. -/
noncomputable def simsRankLogBudget (m d : ℕ) : ℝ :=
  higmanExponent (m+1)-m-1-(4*(m:ℝ)+(m:ℝ)/28*(2*m-d+3))

theorem simsLogProfileBudget_le_rankLog {m d : ℕ} (hm : 256≤m) :
    simsLogProfileBudget m ≤ simsRankLogBudget m d := by
  have h : (256:ℝ)≤m := by exact_mod_cast hm
  unfold simsLogProfileBudget simsRankLogBudget higmanExponent
  push_cast
  nlinarith only [h,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) d)]

def SimsRankLogBranch {m d c : ℕ} (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  (Nonempty (P.Witness G) ∧ (P.totalExponent:ℝ) ≤ simsRankLogBudget m d) ∨ SimsParityRankBudgetBranch P G

def HasSimsRankLogProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m+1)) (c : {j : Fin (m+1) // 3≤j.val}) (P : SimsOuterProfile m d.val c.val.val), SimsRankLogBranch P G

theorem HasSimsLogProfile.rankLog {m : ℕ} {G : FiniteGrp.{0}} (h : HasSimsLogProfile m G) (hm : 256≤m) :
    HasSimsRankLogProfile m G := by
  obtain ⟨d,c,P,hP⟩ := h
  exact ⟨d,c,P,hP.imp_left (fun hp => ⟨hp.1,hp.2.trans (simsLogProfileBudget_le_rankLog hm)⟩)⟩

private theorem rankLog_fixed {m d c : ℕ} (hm : 256≤m) (P : SimsOuterProfile m d c) (hd : d≤m) (hc : 3≤c) :
    (gWith (SimsRankLogBranch P) (2^m):ℝ) ≤ 2^(simsRankLogBudget m d) := by
  classical
  by_cases hraw : (P.totalExponent:ℝ) ≤ simsRankLogBudget m d
  · have hsub : gWith (SimsRankLogBranch P) (2^m) ≤ gWith (fun G => Nonempty (P.Witness G)) (2^m) := by
      apply gWith_le_of_order_cover
      rintro G _ (h | ⟨W,_⟩)
      · exact h.1
      · exact ⟨W⟩
    have hh := (Nat.cast_le (α := ℝ)).mpr (hsub.trans (gWith_simsOuterProfile_le P (by omega)))
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hraw)
  · by_cases hx : ∃ G : FiniteGrp.{0}, Nat.card G=2^m ∧ SimsRankLogBranch P G
    · obtain ⟨G,hG,h⟩ := hx
      let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
      have hsub (G : FiniteGrp.{0}) (h : SimsRankLogBranch P G) : SimsParityRankBudgetBranch P G := h.resolve_left (fun t => hraw t.2)
      obtain ⟨W,_⟩ := hsub G h
      have hp := parityRankBudget_fixed W (by omega : 100 ≤ m) hd hc (hsub G h)
      apply (le_trans ((Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover (fun G _ hF => hsub G hF))) hp).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply le_trans _ (simsLogProfileBudget_le_rankLog hm)
      unfold frattiniRankBudget simsLogProfileBudget
      nlinarith only [sq_nonneg (m:ℝ)]
    · have he : {G : FiniteGrp.{0} | Nat.card G=2^m ∧ SimsRankLogBranch P G}=∅ := Set.not_nonempty_iff_eq_empty.mp hx
      simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
      positivity

private theorem rank_log_profile_count {m d c : ℕ} (hm : 256≤m) (hd : d≤m) (hc : 3≤c) (hcm : c≤m) :
    Nat.card (SimsOuterProfile m d c) ≤ 2^(4*m+(m/28)*(d+2*(m-d)+1)) := by
  let j := m/28
  have hM : m+1≤2^j := profile_bit_size hm
  have hpow : m^(d+2*(m-d)) ≤ 2^(j*(d+2*(m-d))) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  apply (card_simsOuterProfile_le (by omega) hc).trans
  calc
    _ ≤ 2^m*(2^(2*m)*(2^j*(2^(j*(d+2*(m-d)))*2^m))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.mul_le_mul (by omega : d+1 ≤ 2^j) (Nat.mul_le_mul_right _ hpow)))
    _ = _ := by simp only [← pow_add]; congr 1; dsimp only [j]; ring

/-- Counting the profiles at each rank before summing over ranks uses half an allowance. -/
theorem gWith_simsRankLogProfile_le_half {m : ℕ} (hm : 256≤m) :
    (gWith (HasSimsRankLogProfile m) (2^m):ℝ) ≤ 2^(higmanExponent (m+1)-m-1) := by
  classical
  let C := {j : Fin (m+1) // 3≤j.val}
  let : Fintype C := Fintype.ofFinite _
  let j := m/28
  let F (d : Fin (m+1)) (G : FiniteGrp.{0}) := ∃ (c : C) (P : SimsOuterProfile m d.val c.val.val), SimsRankLogBranch P G
  have hM : m+1≤2^j := profile_bit_size hm
  have hC : Nat.card C ≤ 2^j := (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
    ((Nat.card_fin (m+1)).le.trans hM)
  have hj : (28:ℝ)*j ≤ m := by exact_mod_cast (show 28*j≤m by dsimp [j]; omega)
  have hrow (d : Fin (m+1)) : (gWith (F d) (2^m):ℝ) ≤ 2^(higmanExponent (m+1)-m-1-j) := by
    let I := (c : C) × SimsOuterProfile m d.val c.val.val
    let : Fintype I := Fintype.ofFinite _
    have hd : d.val ≤ m := by omega
    have hc : Nat.card I ≤ 2^(4*m+j*(d.val+2*(m-d.val)+2)) := by
      have h := card_simsSigma_le (I := C) (F := fun c => SimsOuterProfile m d.val c.val.val)
        (fun c => rank_log_profile_count hm hd c.property (Nat.le_of_lt_succ c.val.isLt))
      refine h.trans ((Nat.mul_le_mul_right _ hC).trans_eq ?_)
      rw [← pow_add]; congr 1; ring
    have hsum := gWith_le_sum_of_order_cover (fun i : I => SimsRankLogBranch i.2)
      (n := 2^m) (P := F d) (fun G _ h => by obtain ⟨c,P,hP⟩ := h; exact ⟨⟨c,P⟩,hP⟩)
    have hr := (Nat.cast_le (α := ℝ)).mpr hc
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hr
    calc
      _ ≤ ∑ i : I, (gWith (SimsRankLogBranch i.2) (2^m):ℝ) := by exact_mod_cast hsum
      _ ≤ ∑ _ : I, (2:ℝ)^(simsRankLogBudget m d.val) := Finset.sum_le_sum fun i _ => rankLog_fixed hm i.2 hd i.1.property
      _ = (Nat.card I:ℝ)*2^simsRankLogBudget m d.val := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hr (by positivity : 0≤(2:ℝ)^simsRankLogBudget m d.val)).trans (by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold simsRankLogBudget
        push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_ofNat]
        have hpos : (0:ℝ)≤2*m-d.val+3 := by exact_mod_cast (show (0:ℤ)≤2*(m:ℤ)-d.val+3 by omega)
        nlinarith only [mul_le_mul_of_nonneg_right hj hpos])
  have hsum := gWith_le_sum_of_order_cover F (n := 2^m) (P := HasSimsRankLogProfile m) (fun _ _ h => h)
  have hr := (Nat.cast_le (α := ℝ)).mpr hM
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hr
  calc
    _ ≤ ∑ d : Fin (m+1), (gWith (F d) (2^m):ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : Fin (m+1), (2:ℝ)^(higmanExponent (m+1)-m-1-j) := Finset.sum_le_sum fun d _ => hrow d
    _ = ((m+1:ℕ):ℝ)*2^(higmanExponent (m+1)-m-1-j) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hr (by positivity : 0≤(2:ℝ)^(higmanExponent (m+1)-m-1-j))).trans_eq (by
      rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [j]; ring)

end Erdos1160.Higman
