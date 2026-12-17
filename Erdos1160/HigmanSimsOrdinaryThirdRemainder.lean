module

public import Erdos1160.HigmanSimsShallowThirdGroup
import all Erdos1160.RefinedBounds
import all Erdos1160.HigmanSimsFirstHeightBudget

/-! # The finite binary remainder with a nontrivial ordinary third subgroup -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- These ordinary third subgroups are counted by the raw chart using the actual abelianization and generating rank. -/
def OrdinaryThirdHeightPaid (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let d := Group.rank G
  let x := (Nat.card (Abelianization G)).log2-d
  let H := (Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2
  2*d.choose 2+(d+1)*(n-d)*H ≤ x*d.choose 2

/-- Any group satisfying the height inequality is counted. All class-two groups with noncentral squares are counted as well. -/
theorem hasSimsLogProfile_of_ordinary_third {n : ℕ} {G : FiniteGrp.{0}} (hn : 256 ≤ n) (hG : Nat.card G=2^n)
    (h : OrdinaryThirdHeightPaid n G ∨ ((⊤ : Subgroup G).lowerCentralSeries 2=⊥ ∧
      ¬ exponentTwoLayer (⊤ : Subgroup G) ≤ Subgroup.center G)) : HasSimsLogProfile n G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  obtain ⟨_,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,_,_,_⟩ := C.exists_outerProfile hG rfl (C.weight_le_of_card hG)
  have hc : 3 ≤ n := by omega
  have hs := first_excess_split (P := P) hc
  have hd : d ≤ n := by dsimp [d]; omega
  have hH := W.card_ordinary_third hG hc
  refine ⟨⟨d,by omega⟩,⟨⟨n,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,W.exponent_le_of_ordinary_third_cost hn hc ?_⟩⟩
  rcases h with h | ⟨hbot,hnc⟩
  · unfold OrdinaryThirdHeightPaid at h
    simpa only [W.card_abelianization,hH,Nat.log2_two_pow,SimsOuterProfile.firstExcess] using h
  · have hx := W.two_le_firstExcess_of_class_two hG rfl hbot hnc
    rw [hbot,Subgroup.card_bot] at hH
    have hzero : P.tailHeight=0 := Nat.pow_right_injective (by decide : 1<2) (hH.symm.trans (pow_zero 2).symm)
    simpa only [hzero,Nat.mul_zero,Nat.add_zero] using Nat.mul_le_mul_right (d.choose 2) hx

/-- Groups in the finite remainder have nontrivial ordinary third subgroup and violate its exact height credit. -/
def DeepOrdinaryThirdMiddleRankRemainder (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  FiniteParityMiddleRankRemainder n G ∧ ¬ HasSimsLogProfile n G ∧
    (⊤ : Subgroup G).lowerCentralSeries 2 ≠ ⊥ ∧ ¬ OrdinaryThirdHeightPaid n G

/-- An additional family may share the logarithmic allowance. Its complement is carried
through the finite middle-rank count alongside the ordinary third-subgroup constraints. -/
theorem nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family_from {M C : ℕ}
    (hM : 257≤M)
    (A : ℕ → FiniteGrp.{0} → Prop)
    (hA : ∀ n, 256 ≤ n → (gWith (fun G => HasSimsLogProfile n G ∨ A n G) (2^n):ℝ) ≤
      2^(higmanExponent (n+1)-n))
    (h : ∀ n, M ≤ n+1 → n < 3007000000000 →
      (gWith (fun G => DeepOrdinaryThirdMiddleRankRemainder n G ∧ ¬ A n G) (2^n) : ℝ) ≤
        C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) := by
  let O (n : ℕ) (G : FiniteGrp.{0}) :=
    HasSimsOrderedMixedProfile n G ∨ HasSimsFirstHeightProfile n G ∨ HasSimsRawBreadthPairs n G ∨
    HasSimsTerminalProjectionWindow n G ∨ HasSimsCommonFirstDepth n G ∨ HasSimsHighProjectionDepth n G
  let B (n : ℕ) (G : FiniteGrp.{0}) :=
    (HasSimsSmallCoreUnitTailProfile n G ∨ HasSimsSmallCoreLongDoubleFourth n G) ∨
      HasSimsFourthHeightAtFour n G ∨ O n G
  apply nonabelianMiddleRankPowerBound_of_two_counted_families (M := M) (fun n G => HasSimsLogProfile n G ∨ A n G) B hA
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
    let F (G : FiniteGrp.{0}) := NonabelianMiddleRankFamily n G ∧ ¬ (HasSimsLogProfile n G ∨ A n G) ∧ ¬ B n G
    have hparity (G : FiniteGrp.{0}) (hG : Nat.card G=2^n) (h : F G) : ParityMiddleRankRemainder n G := by
      obtain ⟨hmid,hlog,hb⟩ := h
      have ha : ¬ HasSimsParityRankBudgetProfile n G := by
        rintro ⟨d,c,P,h⟩
        exact hlog (Or.inl ⟨d,c,P,Or.inr h⟩)
      have hF : ¬ HasSimsFrattiniRankBudgetProfile n G := fun hp => ha (hp.parity hG)
      have hprev : ¬ HasSimsRankBudgetProfile n G := fun hp => hF (hp.frattini hG)
      exact ⟨⟨⟨⟨hmid,fun hold => hprev (hasSimsRankBudgetProfile_of_offCritical_or_variableWedge hG hold),hb⟩,
        hprev⟩,hF⟩,ha⟩
    by_cases hcut : n < 3007000000000
    · apply le_trans _ (h n (by omega) hcut)
      apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover (P := F) ?_)
      intro G hG hF
      have hR := hparity G hG hF
      have hfinite : FiniteParityMiddleRankRemainder n G := by
        refine ⟨hR,?_,?_,fun hn' => ⟨hR.quartic_gap hG hn',hR.abelianization_excess_square hG hn'⟩⟩
        · exact lt_of_not_ge (fun hz => not_parityMiddleRankRemainder_of_rank_complement hG hz hR)
        · exact lt_of_not_ge (fun hA => hR.2 (hasSimsParityRankBudgetProfile_of_abelianization_square (by omega) hG hA))
      have hlog : ¬ HasSimsLogProfile n G := fun hp => hF.2.1 (Or.inl hp)
      exact ⟨⟨hfinite,hlog,fun hb => hlog (hasSimsLogProfile_of_ordinary_third (by omega) hG
        (Or.inr ⟨hb,hF.1.2.2.2.2⟩)),fun hp => hlog (hasSimsLogProfile_of_ordinary_third (by omega) hG (Or.inl hp))⟩,
        fun hp => hF.2.1 (Or.inr hp)⟩
    · have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ F G}=∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨G,hG,hF⟩
        exact not_parityMiddleRankRemainder_of_rank_gap hG (by omega) (hparity G hG hF)
      change (gWith F (2^n):ℝ) ≤ _
      simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
      positivity

/-- An additional family may share the logarithmic allowance. Its complement is carried
through the finite middle-rank count alongside the ordinary third-subgroup constraints. -/
theorem nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family {C : ℕ}
    (A : ℕ → FiniteGrp.{0} → Prop)
    (hA : ∀ n, 256 ≤ n → (gWith (fun G => HasSimsLogProfile n G ∨ A n G) (2^n):ℝ) ≤
      2^(higmanExponent (n+1)-n))
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (fun G => DeepOrdinaryThirdMiddleRankRemainder n G ∧ ¬ A n G) (2^n) : ℝ) ≤
        C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound 257 (C+2) := by
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family_from (M := 257) le_rfl A hA
  exact fun n hn => h n (by omega)

/-- The finite middle-rank bound requires only groups beyond class two that exceed the ordinary third height credit. -/
theorem nonabelianMiddleRankPowerBound_of_deep_ordinary_third {C : ℕ}
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (DeepOrdinaryThirdMiddleRankRemainder n) (2^n) : ℝ) ≤ C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound 257 (C+2) := by
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family (fun _ _ => False)
  · intro n hn
    simpa only [or_false] using gWith_simsLogProfile_le_higman hn
  · simpa only [not_false_eq_true,and_true] using h

/-- The coefficient-sixteen power estimate follows from seven allowances for the deeper finite remainder. -/
theorem powerUpperBound_257_sixteen_of_deep_ordinary_third
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (DeepOrdinaryThirdMiddleRankRemainder n) (2^n) : ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 :=
  powerUpperBound_of_nonabelian (C := 15) (by decide) (nonabelianPowerBound_of_middleRank (C := 9) (by decide)
    (nonabelianMiddleRankPowerBound_of_deep_ordinary_third h))

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_deep_ordinary_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_deep_ordinary_third
