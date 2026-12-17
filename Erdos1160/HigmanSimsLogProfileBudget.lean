module

public import Erdos1160.HigmanSimsRankGapInterval
import all Erdos1160.HigmanSimsParityRankUnion
import all Erdos1160.HigmanSimsOuterProfile

/-! # The logarithmic cost of the Sims profile data at finite exponents -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem profile_bit_size {m : ℕ} (hm : 256 ≤ m) : m+1 ≤ 2^(m/28) := by
  have hblock (k : ℕ) (hk : 9 ≤ k) : 28*k+28 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ h => rw [pow_succ]; omega
  have h := hblock (m/28) (by omega)
  omega

private theorem card_simsOuterProfile_log_bound {m d c : ℕ} (hm : 256 ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m) (hd : d ≤ m) :
    Nat.card (SimsOuterProfile m d c) ≤ 2^(4*m+(m/28)*(2*m+1)) := by
  let j := m/28
  have hm' : m+1 ≤ 2^j := profile_bit_size hm
  have hs : m^(d+2*(m-d)) ≤ 2^(j*(2*m)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by omega : m ≤ 2^j) _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
  apply (card_simsOuterProfile_le (by omega) hc).trans
  calc
    _ ≤ 2^m*(2^(2*m)*(2^j*(2^(j*(2*m))*2^m))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.mul_le_mul (by omega : d+1 ≤ 2^j) (Nat.mul_le_mul_right _ hs)))
    _ = _ := by simp only [← pow_add]; congr 1; dsimp only [j]; ring

/-- The full raw digit count may use the remaining exponent after the logarithmic profile data are counted. -/
noncomputable def simsLogProfileBudget (m : ℕ) : ℝ := (2/27:ℝ)*m^3-(8/25:ℝ)*m^2

def SimsLogProfileBranch {m d c : ℕ} (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  (Nonempty (P.Witness G) ∧ (P.totalExponent:ℝ) ≤ simsLogProfileBudget m) ∨ SimsParityRankBudgetBranch P G

def HasSimsLogProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m+1)) (c : {j : Fin (m+1) // 3 ≤ j.val}) (P : SimsOuterProfile m d.val c.val.val), SimsLogProfileBranch P G

/-- One branch costing the logarithmic digit budget per profile uses at most half an allowance. -/
theorem gWith_log_profile_family_le_half {m : ℕ} (hm : 256 ≤ m)
    (A : {d c : ℕ} → SimsOuterProfile m d c → FiniteGrp.{0} → Prop)
    (hcount : ∀ {d c} (P : SimsOuterProfile m d c), d ≤ m → 3 ≤ c →
      (gWith (A P) (2^m) : ℝ) ≤ 2^(simsLogProfileBudget m)) :
    (gWith (fun G => ∃ (d : Fin (m+1)) (c : {j : Fin (m+1) // 3 ≤ j.val})
      (P : SimsOuterProfile m d.val c.val.val), A P G) (2^m) : ℝ) ≤ 2^(higmanExponent (m+1)-m-1) := by
  classical
  let C := {j : Fin (m+1) // 3 ≤ j.val}
  let : Fintype C := Fintype.ofFinite _
  let I := Σ d : Fin (m+1), (c : C) × SimsOuterProfile m d.val c.val.val
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) := A i.2.2
  let j := m/28
  have hM := profile_bit_size hm
  have hC : Nat.card C ≤ m+1 := (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_fin _)
  have hI : Nat.card I ≤ 2^(4*m+j*(2*m+3)) := by
    have hh := card_simsSigma_le (I := Fin (m+1)) (F := fun d => (c : C) × SimsOuterProfile m d.val c.val.val)
      (fun d => (card_simsSigma_le (I := C) (F := fun c => SimsOuterProfile m d.val c.val.val)
        (fun c => card_simsOuterProfile_log_bound hm c.property (Nat.le_of_lt_succ c.val.isLt) (Nat.le_of_lt_succ d.isLt))).trans
          (Nat.mul_le_mul_right _ hC))
    rw [Nat.card_fin] at hh
    refine hh.trans ((Nat.mul_le_mul hM (Nat.mul_le_mul_right _ hM)).trans_eq ?_)
    simp only [← pow_add]; congr 1; dsimp only [j]; ring
  have hsum : gWith (fun G => ∃ (d : Fin (m+1)) (c : {j : Fin (m+1) // 3 ≤ j.val}) (P : SimsOuterProfile m d.val c.val.val), A P G) (2^m) ≤ ∑ i, gWith (F i) (2^m) := by
    apply gWith_le_sum_of_order_cover
    rintro G _ ⟨d,c,P,h⟩
    exact ⟨⟨d,c,P⟩,h⟩
  have hIr := (Nat.cast_le (α := ℝ)).mpr hI
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hIr
  have hj : (28:ℝ)*j ≤ m := by exact_mod_cast (show 28*j ≤ m by dsimp [j]; omega)
  have hmR : (256:ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ ∑ i : I, (gWith (F i) (2^m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2:ℝ)^(simsLogProfileBudget m) := Finset.sum_le_sum fun i _ => hcount i.2.2 (Nat.le_of_lt_succ i.1.isLt) i.2.1.property
    _ = (Nat.card I : ℝ)*(2:ℝ)^(simsLogProfileBudget m) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hIr (by positivity : 0 ≤ (2:ℝ)^simsLogProfileBudget m)).trans (by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold simsLogProfileBudget higmanExponent
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) m),hj,hmR,
        mul_le_mul_of_nonneg_right hmR (Nat.cast_nonneg (α := ℝ) m)])

/-- The raw and parity branches together retain half an allowance for another fixed-profile code. -/
theorem gWith_simsLogProfile_le_half {m : ℕ} (hm : 256 ≤ m) :
    (gWith (HasSimsLogProfile m) (2^m) : ℝ) ≤ 2^(higmanExponent (m+1)-m-1) := by
  classical
  apply gWith_log_profile_family_le_half hm (fun P => SimsLogProfileBranch P)
  intro d c P hd hc
  by_cases hraw : (P.totalExponent:ℝ) ≤ simsLogProfileBudget m
  · have hsub : gWith (SimsLogProfileBranch P) (2^m) ≤ gWith (fun G => Nonempty (P.Witness G)) (2^m) := by
      apply gWith_le_of_order_cover
      rintro G _ (h | ⟨W,_⟩)
      · exact h.1
      · exact ⟨W⟩
    have hh := (Nat.cast_le (α := ℝ)).mpr (hsub.trans (gWith_simsOuterProfile_le P (by omega)))
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hraw)
  · by_cases hx : ∃ G : FiniteGrp.{0}, Nat.card G=2^m ∧ SimsLogProfileBranch P G
    · obtain ⟨G,hG,h⟩ := hx
      let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
      have hsub (G : FiniteGrp.{0}) (h : SimsLogProfileBranch P G) : SimsParityRankBudgetBranch P G := h.resolve_left (fun t => hraw t.2)
      obtain ⟨W,_⟩ := hsub G h
      have hp := parityRankBudget_fixed W (by omega : 100 ≤ m) hd hc (hsub G h)
      apply (le_trans ((Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover (fun G _ hF => hsub G hF))) hp).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold frattiniRankBudget simsLogProfileBudget
      nlinarith only [sq_nonneg (m:ℝ)]
    · have he : {G : FiniteGrp.{0} | Nat.card G=2^m ∧ SimsLogProfileBranch P G}=∅ := Set.not_nonempty_iff_eq_empty.mp hx
      simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
      positivity

/-- The enlarged raw family and all the parity-table families together use one Higman allowance. -/
theorem gWith_simsLogProfile_le_higman {m : ℕ} (hm : 256 ≤ m) :
    (gWith (HasSimsLogProfile m) (2^m) : ℝ) ≤ 2^(higmanExponent (m+1)-m) := by
  exact (gWith_simsLogProfile_le_half hm).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_simsLogProfile_le_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsLogProfile_le_higman
