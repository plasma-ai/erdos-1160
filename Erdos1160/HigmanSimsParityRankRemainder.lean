module

public import Erdos1160.HigmanSimsParityRankUnion
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-!
# The intrinsic middle-rank remainder at arbitrary ordinary radices
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The groups remaining after summing all eligible raw and parity-table profiles. -/
def ParityMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  FrattiniMiddleRankRemainder m G ∧ ¬ HasSimsParityRankBudgetProfile m G

/-- Every remaining group has an actual least-core chart in the narrow critical
rank band. At least two of its abelianization bits exceed its generating rank. -/
theorem ParityMiddleRankRemainder.exists_criticalProfile {m : ℕ} {G : FiniteGrp.{0}}
    (h : ParityMiddleRankRemainder m G) (hG : Nat.card G=2^m) (hm : 6000000000000 ≤ m) :
    let d := Group.rank G
    let z := m-d
    ∃ (S : SimsPrescribedFirstSecond G) (P : SimsOuterProfile m d m) (_W : P.Witness G),
      P.coreSize=S.flag.length ∧ S.second.size=P.layout.layerSize 2 ∧ 2≤P.firstExcess ∧
      1000000000000≤z ∧ 199*z≤100*d ∧ 100*d≤201*z ∧
      (P.coreSize≤95 ∨ ¬ P.layout.layerSize 2+4≤(P.coreSize-1).choose 2) := by
  intro d z
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have hmid := h.1.1.1.1.2.1
  have hmz : m≤6*z := by dsimp only [d,z]; omega
  have hz : 1000000000000≤z := by omega
  have hc : 3≤m := by omega
  have hd : d≤m := by dsimp only [z] at hz; omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,h₂,_⟩ := C.exists_parityRankProfile S hG rfl (C.weight_le_of_card hG)
  have hrank : 5*z<3*d := by
    by_contra! hn
    exact h.2 (hasSimsParityRankBudgetProfile_of_lowRank hG rfl hc (by omega) hn)
  have htri : P.coreSize≤95 ∨ ¬ P.layout.layerSize 2+4≤(P.coreSize-1).choose 2 := by
    by_contra! hn
    exact h.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inr ⟨S,hcore,h₂,by omega,hn.2,Or.inl hrank.le⟩⟩
  have hA := h.1.lt_card_abelianization_twice hG hm
  rw [W.card_abelianization] at hA
  have hhe : d+1<P.height 1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hA
  have hx : 2≤P.firstExcess := by change 2≤P.height 1-d; omega
  have hr : P.layout.layerSize 2≤z := by
    have hsplit := first_excess_split (P := P) hc
    have hr := layerSize_le_height P 2
    dsimp only [d,z]; omega
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072≤z) hr htri
  have hsmall : 500000*P.coreSize≤z := by
    by_cases he : P.coreSize≤1500000
    · omega
    · have hprod := Nat.mul_le_mul_right P.coreSize (by omega : 1500000≤P.coreSize)
      nlinarith only [hs,hprod]
  have hg := h.1.rank_gap_lt W hd hc le_rfl
  change ((d:ℝ)-2*z)^2 < 189*(m:ℝ)+27*P.coreSize*z at hg
  have hsr : 500000*(P.coreSize:ℝ)≤z := by exact_mod_cast hsmall
  have hmr : (m:ℝ)≤6*z := by exact_mod_cast hmz
  have hzr : (1000000000000:ℝ)≤z := by exact_mod_cast hz
  have hmargin : ((d:ℝ)-2*z)^2 < ((z:ℝ)/100)^2 := by
    nlinarith only [hg,hmr,mul_le_mul_of_nonneg_right hsr (Nat.cast_nonneg (α := ℝ) z),
      mul_nonneg (sub_nonneg.mpr hzr) (Nat.cast_nonneg (α := ℝ) z)]
  have hdist : |(d:ℝ)-2*z| < (z:ℝ)/100 := by
    by_contra! hn
    have hs := pow_le_pow_left₀ (by positivity : 0≤(z:ℝ)/100) hn 2
    rw [sq_abs] at hs
    linarith only [hs,hmargin]
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hdist
  exact ⟨S,P,W,hcore,h₂,hx,hz,
    by exact_mod_cast (show 199*(z:ℝ)≤100*d by linarith only [hlo]),
    by exact_mod_cast (show 100*(d:ℝ)≤201*z by linarith only [hhi]),htri⟩

/-- The middle-rank allowance needs only the intrinsic parity remainder. -/
theorem nonabelianMiddleRankPowerBound_of_parity_remainder {M C : ℕ}
    (h : ∀ n, M≤n+1 → (gWith (ParityMiddleRankRemainder n) (2^n) : ℝ) ≤
      C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound (max 6000000000001 M) (C+2) := by
  let O (n : ℕ) (G : FiniteGrp.{0}) :=
    HasSimsOrderedMixedProfile n G ∨ HasSimsFirstHeightProfile n G ∨ HasSimsRawBreadthPairs n G ∨
    HasSimsTerminalProjectionWindow n G ∨ HasSimsCommonFirstDepth n G ∨ HasSimsHighProjectionDepth n G
  let B (n : ℕ) (G : FiniteGrp.{0}) :=
    (HasSimsSmallCoreUnitTailProfile n G ∨ HasSimsSmallCoreLongDoubleFourth n G) ∨
      HasSimsFourthHeightAtFour n G ∨ O n G
  rw [← show max 257 (max 6000000000001 M) = max 6000000000001 M by omega]
  refine nonabelianMiddleRankPowerBound_of_two_counted_families HasSimsParityRankBudgetProfile B
    (fun n hn => gWith_simsParityRankBudgetProfile_le_higman (by omega : 100 ≤ n)) ?_ ?_
  · intro n hn
    apply gWith_simsSmallCoreTails_or_family_le_higman_of_double (by omega : 16 ≤ n)
      (fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
    have hc := gWith_le_add_of_cover (2^n) (P := fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
      (Q := HasSimsFourthHeightAtFour n) (R := O n) (fun _ hG => hG)
    calc
      _ ≤ (gWith (HasSimsFourthHeightAtFour n) (2^n) : ℝ)+gWith (O n) (2^n) := by exact_mod_cast hc
      _ ≤ _ := (add_le_add (gWith_simsFourthHeightAtFour_le_higman n)
        (gWith_simsOrderedSites_or_firstHeight_or_mixedDepth_le_higman n)).trans_eq (by ring)
  · intro n hn
    refine le_trans ?_ (h n (by omega))
    apply (Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover ?_)
    rintro G hG ⟨hmid,ha,hb⟩
    have hF : ¬ HasSimsFrattiniRankBudgetProfile n G := fun hp => ha (hp.parity hG)
    have hprev : ¬ HasSimsRankBudgetProfile n G := fun hp => hF (hp.frattini hG)
    exact ⟨⟨⟨⟨hmid,fun hold => hprev (hasSimsRankBudgetProfile_of_offCritical_or_variableWedge hG hold),hb⟩,
      hprev⟩,hF⟩,ha⟩

end Erdos1160

/--
info: 'Erdos1160.ParityMiddleRankRemainder.exists_criticalProfile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ParityMiddleRankRemainder.exists_criticalProfile

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_parity_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_parity_remainder
