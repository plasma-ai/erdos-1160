module

public import Erdos1160.HigmanSimsRankLogCount
import all Erdos1160.HigmanSimsRankLogCount
import all Erdos1160.HigmanSimsOuterProfile
import Erdos1160.HigmanSimsCurrentSiteCount
import all Erdos1160.HigmanSimsLogProfileBudget
import all Erdos1160.RefinedBounds

/-! # Encode the core by its underlying subset of the first layer -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem site_subset_bound {m d c : ℕ} (z : Composition m) (L : SimsRankLayout z.length d c)
    (s : Fin (d+1)) (hm : 0<m) (hc : 3≤c) :
    Nat.card (SimsCurrentSites L.val.val s.val) ≤ 2^d*m^(2*(m-d)) := by
  have hs := simsFirstThreeLayerSize_le L hc
  have hlen := z.length_le
  have hd : s.val≤m := by have := s.isLt; omega
  have hr : L.val.val.layerSize 2≤m := by omega
  apply card_simsCurrentSites_le.trans
  rw [L.property]
  apply Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (Nat.mul_le_mul
    (Nat.pow_le_pow_left hd _) ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.mul_le_mul hr hd) _))))
  rw [mul_pow,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hm (by omega)

private theorem subset_outer_radices_le {m d c : ℕ}
    (z : Composition m) (hm : 0 < m) (hc : 3 ≤ c) :
    Nat.card (Σ L : SimsRankLayout z.length d c, Σ s : Fin (d + 1),
      SimsCurrentSites L.val.val s.val × SimsBreadthAlphabet (simsRadixProfileHeight z L) c) ≤
      2 ^ (m + c) * ((d + 1) * ((2^d*m^(2*(m-d))) * 2 ^ m)) := by
  classical
  let : Fintype (SimsRankLayout z.length d c) := Fintype.ofFinite _
  apply (card_simsSigma_le _).trans
  · apply Nat.mul_le_mul_right
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      ((card_simsWeightChartLayouts_le c).trans
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right z.length_le c)))
  · intro L
    refine (card_simsSigma_le (M := (2^d*m^(2*(m-d))) * 2 ^ m) (fun s => ?_)).trans_eq ?_
    · rw [Nat.card_prod]
      apply Nat.mul_le_mul
      · exact site_subset_bound z L s hm hc
      · exact (card_simsBreadthAlphabet_le _ _).trans_eq
          (congrArg (fun e => 2 ^ e) (sum_simsRadixProfileHeight z L))
    · rw [Nat.card_fin]

/-- The outer profile costs one radix composition, one bounded layout, the
defining sites, and at most one bit per unit of height for the breadths. -/
theorem subset_outer_le {m d c : ℕ} (hm : 0 < m) (hc : 3 ≤ c) :
    Nat.card (SimsOuterProfile m d c) ≤
      2 ^ (m - 1) * (2 ^ (m + c) * ((d + 1) * ((2^d*m^(2*(m-d))) * 2 ^ m))) := by
  classical
  refine (card_simsSigma_le (fun z => subset_outer_radices_le z hm hc)).trans_eq ?_
  rw [Nat.card_eq_fintype_card (α := Composition m), composition_card]

/-- The core subset costs one bit per generator. Only marks after the first layer use position indices. -/
noncomputable def simsSubsetLogBudget (m d : ℕ) : ℝ :=
  higmanExponent (m+1)-m-1-(4*(m:ℝ)+d+(m:ℝ)/28*(2*(m-d)+3))

theorem simsRankLogBudget_le_subsetLog {m d : ℕ} (hm : 256≤m) :
    simsRankLogBudget m d ≤ simsSubsetLogBudget m d := by
  have h : (256:ℝ)≤m := by exact_mod_cast hm
  unfold simsRankLogBudget simsSubsetLogBudget
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)]

def SimsSubsetLogBranch {m d c : ℕ} (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  (Nonempty (P.Witness G) ∧ (P.totalExponent:ℝ) ≤ simsSubsetLogBudget m d) ∨ SimsRankLogBranch P G

def HasSimsSubsetLogProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m+1)) (c : {j : Fin (m+1) // 3≤j.val}) (P : SimsOuterProfile m d.val c.val.val), SimsSubsetLogBranch P G

theorem HasSimsRankLogProfile.subsetLog {m : ℕ} {G : FiniteGrp.{0}} (h : HasSimsRankLogProfile m G) :
    HasSimsSubsetLogProfile m G := by
  obtain ⟨d,c,P,h⟩ := h
  exact ⟨d,c,P,Or.inr h⟩

private theorem subsetLog_fixed {m d c : ℕ} (hm : 256≤m) (P : SimsOuterProfile m d c) (hd : d≤m) (hc : 3≤c) :
    (gWith (SimsSubsetLogBranch P) (2^m):ℝ) ≤ 2^(simsSubsetLogBudget m d) := by
  by_cases hraw : (P.totalExponent:ℝ) ≤ simsSubsetLogBudget m d
  · have hsub : gWith (SimsSubsetLogBranch P) (2^m) ≤ gWith (fun G => Nonempty (P.Witness G)) (2^m) := by
      apply gWith_le_of_order_cover
      rintro G _ (h | h | ⟨W,_⟩)
      · exact h.1
      · exact h.1
      · exact ⟨W⟩
    have hh := (Nat.cast_le (α := ℝ)).mpr (hsub.trans (gWith_simsOuterProfile_le P (by omega)))
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hraw)
  · have hsub : gWith (SimsSubsetLogBranch P) (2^m) ≤ gWith (SimsRankLogBranch P) (2^m) :=
      gWith_le_of_order_cover (fun _ _ h => h.resolve_left (fun hp => hraw hp.2))
    exact ((Nat.cast_le (α := ℝ)).mpr hsub).trans ((rankLog_fixed hm P hd hc).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (simsRankLogBudget_le_subsetLog hm)))

private theorem subset_log_profile_count {m d c : ℕ} (hm : 256≤m) (hd : d≤m) (hc : 3≤c) (hcm : c≤m) :
    Nat.card (SimsOuterProfile m d c) ≤ 2^(4*m+d+(m/28)*(2*(m-d)+1)) := by
  let j := m/28
  have hM : m+1≤2^j := profile_bit_size hm
  have hpow : m^(2*(m-d)) ≤ 2^(j*(2*(m-d))) := by
    rw [pow_mul (2:ℕ) j]
    exact Nat.pow_le_pow_left (by omega) _
  apply (subset_outer_le (by omega) hc).trans
  calc
    _ ≤ 2^m*(2^(2*m)*(2^j*((2^d*2^(j*(2*(m-d))))*2^m))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.mul_le_mul (by omega : d+1 ≤ 2^j) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))))
    _ = _ := by simp only [← pow_add]; congr 1; dsimp only [j]; ring

/-- Counting the profiles at each rank before summing over ranks uses half an allowance. -/
theorem gWith_simsSubsetLogProfile_le_half {m : ℕ} (hm : 256≤m) :
    (gWith (HasSimsSubsetLogProfile m) (2^m):ℝ) ≤ 2^(higmanExponent (m+1)-m-1) := by
  classical
  let C := {j : Fin (m+1) // 3≤j.val}
  let : Fintype C := Fintype.ofFinite _
  let j := m/28
  let F (d : Fin (m+1)) (G : FiniteGrp.{0}) := ∃ (c : C) (P : SimsOuterProfile m d.val c.val.val), SimsSubsetLogBranch P G
  have hM : m+1≤2^j := profile_bit_size hm
  have hC : Nat.card C ≤ 2^j := (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
    ((Nat.card_fin (m+1)).le.trans hM)
  have hj : (28:ℝ)*j ≤ m := by exact_mod_cast (show 28*j≤m by dsimp [j]; omega)
  have hrow (d : Fin (m+1)) : (gWith (F d) (2^m):ℝ) ≤ 2^(higmanExponent (m+1)-m-1-j) := by
    let I := (c : C) × SimsOuterProfile m d.val c.val.val
    let : Fintype I := Fintype.ofFinite _
    have hd : d.val ≤ m := by omega
    have hc : Nat.card I ≤ 2^(4*m+d.val+j*(2*(m-d.val)+2)) := by
      have h := card_simsSigma_le (I := C) (F := fun c => SimsOuterProfile m d.val c.val.val)
        (fun c => subset_log_profile_count hm hd c.property (Nat.le_of_lt_succ c.val.isLt))
      refine h.trans ((Nat.mul_le_mul_right _ hC).trans_eq ?_)
      rw [← pow_add]; congr 1; ring
    have hsum := gWith_le_sum_of_order_cover (fun i : I => SimsSubsetLogBranch i.2)
      (n := 2^m) (P := F d) (fun G _ h => by obtain ⟨c,P,hP⟩ := h; exact ⟨⟨c,P⟩,hP⟩)
    have hr := (Nat.cast_le (α := ℝ)).mpr hc
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hr
    calc
      _ ≤ ∑ i : I, (gWith (SimsSubsetLogBranch i.2) (2^m):ℝ) := by exact_mod_cast hsum
      _ ≤ ∑ _ : I, (2:ℝ)^(simsSubsetLogBudget m d.val) := Finset.sum_le_sum fun i _ => subsetLog_fixed hm i.2 hd i.1.property
      _ = (Nat.card I:ℝ)*2^simsSubsetLogBudget m d.val := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hr (by positivity : 0≤(2:ℝ)^simsSubsetLogBudget m d.val)).trans (by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold simsSubsetLogBudget
        push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_ofNat]
        have hpos : (0:ℝ)≤2*(m-d.val)+3 := by exact_mod_cast (show (0:ℤ)≤2*((m:ℤ)-d.val)+3 by omega)
        nlinarith only [mul_le_mul_of_nonneg_right hj hpos])
  have hsum := gWith_le_sum_of_order_cover F (n := 2^m) (P := HasSimsSubsetLogProfile m) (fun _ _ h => h)
  have hr := (Nat.cast_le (α := ℝ)).mpr hM
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hr
  calc
    _ ≤ ∑ d : Fin (m+1), (gWith (F d) (2^m):ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : Fin (m+1), (2:ℝ)^(higmanExponent (m+1)-m-1-j) := Finset.sum_le_sum fun d _ => hrow d
    _ = ((m+1:ℕ):ℝ)*2^(higmanExponent (m+1)-m-1-j) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hr (by positivity : 0≤(2:ℝ)^(higmanExponent (m+1)-m-1-j))).trans_eq (by
      rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [j]; ring)

end Erdos1160.Higman
