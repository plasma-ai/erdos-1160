module

public import Erdos1160.MovingSocleComponentCensus
public import Erdos1160.EventualUnboundedOddPartSolution
import all Erdos1160.ChiefFactorLogBound

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The full square budget suffices on an actual simple factor. -/
def MovingSocleFactorFits (m : ℕ) (S : FiniteGrp.{0}) : Prop :=
  MovingSocleOrderFits m (Nat.card S) ∧
    2*ordProj[2] (Nat.card S)*ordProj[2] (Nat.card (OuterAutomorphismGroup S)) ≤ oddPart (Nat.card S)^2

theorem movingSocleFactorFits_of_repeated_sylow {m : ℕ} {S : FiniteGrp.{0}} [IsSimpleGroup S]
    (hn : ¬ IsMulCommutative S) (hw : MovingSocleOrderFits m (Nat.card S))
    (h : HasRepeatedSylowBinaryBudget 0 S) : MovingSocleFactorFits m S :=
  ⟨hw,by simpa only [pow_zero,one_mul] using factor_binary_charge_le_of_repeated_sylow hn h⟩

private theorem two_le_oddPart_simple {S : FiniteGrp.{0}} [IsSimpleGroup S] (hn : ¬ IsMulCommutative S) :
    2 ≤ oddPart (Nat.card S) := by
  by_contra! h
  have h1 : oddPart (Nat.card S) = 1 := by have := (odd_oddPart (Nat.card_pos (α := S)).ne').pos; omega
  have hp : IsPGroup 2 S := isPGroup_iff_card_dvd_pow.mpr ⟨_,(eq_two_pow_of_oddPart_eq_one h1).dvd⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent S := hp.isNilpotent
  exact hn (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance))

/-- This profile can contain arbitrarily many nonisomorphic simple factors.
All outer quotients and solvable radicals are allowed. -/
theorem not_unboundedNonsolvableSixFactorClass_of_moving_factor_profile
    {G : FiniteGrp.{0}} {m n j : ℕ} (a : ℕ → ℕ) (Q : ℕ) (hm : 1000000 ≤ m)
    (hG : Nat.card G = n) (hnm : n < 2^m)
    (F : Fin (j+1) → FiniteGrp.{0}) [∀ i, IsSimpleGroup (F i)] (hN : ∀ i, ¬ IsMulCommutative (F i))
    (hD : HasRadicalFreeSocleType (∀ i, F i) (FiniteGrp.of (G ⧸ solvableRadical G)))
    (hF : ∀ i, MovingSocleFactorFits m (F i)) : ¬ unboundedNonsolvableSixFactorClass a Q m n G := by
  classical
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  let d := Nat.card D
  let s (i : Fin (j+1)) := Nat.card (F i)
  have hn : 0 < n := hG ▸ Nat.card_pos
  have hdn : d ∣ n := hG ▸ (solvableRadical G).card_quotient_dvd_card
  have hdm : d < 2^m := (Nat.le_of_dvd hn hdn).trans_lt hnm
  have hs (i) : 0 < s i := Nat.card_pos
  have hd : (∏ i, s i) ∣ d := moving_socle_product_dvd F hD
  have hk := moving_socle_length_le_odd_height s hn hnm (hd.trans hdn) (fun i => two_le_oddPart_simple (hN i))
  have hkm : j+1 ≤ m := by omega
  have hw := moving_socle_tuple_bits s Nat.card_pos hdm hm hkm hs hd (fun i => (hF i).1)
  have hlen : j < d.primeFactorsList.length := by
    rw [primeFactorsList_length_eq_sum_add_quotient_of_prod_dvd Nat.card_pos s hs hd]
    have hh : ∑ i, (1 : ℕ) ≤ ∑ i, (s i).primeFactorsList.length :=
      Finset.sum_le_sum (fun i _ => (by decide : 1 ≤ 2).trans (two_le_primeFactorsList_length_of_nonabelian (F i) (hN i)))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one] at hh
    omega
  let r (i : Fin (j+1)) : Fin d := ⟨s i-1,by
    have := Nat.le_of_dvd (show 0 < d from Nat.card_pos) ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hd)
    have := hs i
    omega⟩
  have he : socleProfileFactorOrder r = s := by funext i; change s i-1+1=s i; have := hs i; omega
  have hcheap (b : ℕ) (hb : movingSocleTupleBits (j+1) m ≤ b) :
      HasLowCostSocleProfileWith (fun w => gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) w) b D := by
    refine ⟨D,⟨MulEquiv.refl _⟩,Or.inr ⟨⟨j,hlen⟩,r,?_,?_⟩⟩
    · rw [he]
      exact (hw.trans (Nat.pow_le_pow_right (by decide) hb)).trans (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos _))
    · rw [he]
      exact ⟨F,fun i => ⟨rfl,inferInstance,hN i⟩,hD⟩
  rintro ⟨⟨⟨_,_,_,hlight⟩,hhigh⟩,hodd,_,_⟩
  by_cases hrow : 7*n.factorization 2 ≤ 5*m
  · exact hlight ⟨hrow,1,hcheap _ (movingSocleTupleBits_light hm hkm)⟩
  · have ha := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((Nat.ordProj_le 2 hn.ne').trans_lt hnm)
    have hh : 5*m < 7*n.factorization 2 := by omega
    have hbits := (Nat.le_log2 (odd_oddPart hn.ne').pos.ne').mpr ((le_max_right Q _).trans hodd.le)
    have hbin := binaryPart_le_of_factorwise_socle_allowance (z := 0) F hN D hD
      (fun i => by simpa only [pow_zero,one_mul] using (hF i).2)
    have hdy : 2^(n.factorization 2) * oddPart n < 2^m := by rw [two_pow_mul_oddPart]; exact hnm
    have hcut := small_core_cutoff_le_highSocleCoreCutoff (odd_oddPart hn.ne').pos hdy
    have hcore : HasSmallTwoPartCoreQuotient (highSocleCoreCutoff (n.factorization 2) m) G := hasSmallTwoPartCoreQuotient_of_terminal_binary_allowance (b := 0) hG
      (U := highSocleCoreCutoff (n.factorization 2) m)
      (by simpa only [Nat.add_zero] using hcut)
      (by
        change ordProj[2] (Nat.card D) ≤ 2^0*oddPart (Nat.card D)^2
        simpa only [Nat.mul_zero,pow_zero,one_mul] using hbin)
    exact hhigh ⟨⟨hbits,hh⟩,Or.inr (Or.inr (Or.inl ⟨hcore,hcheap _ (movingSocleTupleBits_high hm ha hh hk)⟩))⟩

/-- Every actual profile of a surviving group contains an unaffordable factor order or a binary imbalance. -/
theorem exists_large_or_binary_unbalanced_factor_of_unboundedNonsolvableSixFactorClass
    {G : FiniteGrp.{0}} {m n : ℕ} {a : ℕ → ℕ} {Q : ℕ} (hm : 1000000 ≤ m)
    (hG : Nat.card G = n) (hnm : n < 2^m) (hr : unboundedNonsolvableSixFactorClass a Q m n G) :
    ∃ (j : ℕ) (F : Fin (j+1) → FiniteGrp.{0}),
      HasRadicalFreeSocleType (∀ i, F i) (FiniteGrp.of (G ⧸ solvableRadical G)) ∧
      (∀ i, IsSimpleGroup (F i) ∧ ¬ IsMulCommutative (F i)) ∧ ∃ i,
        Nat.card (F i) ∣ Nat.card (G ⧸ solvableRadical G) ∧
          (m < 10000*(Nat.card (F i)*((Nat.card (F i)).log2+1)^2) ∨
            oddPart (Nat.card (F i))^2 < 2*ordProj[2] (Nat.card (F i))*ordProj[2] (Nat.card (OuterAutomorphismGroup (F i)))) := by
  classical
  obtain ⟨j,F,he,hF,_⟩ := hr.2.2.2
  let : ∀ i, IsSimpleGroup (F i) := fun i => (hF i).1
  have hD : HasRadicalFreeSocleType (∀ i, F i) (FiniteGrp.of (G ⧸ solvableRadical G)) :=
    ⟨quotient_solvableRadical_no_solvable_normal_subgroup G,he⟩
  refine ⟨j,F,hD,hF,?_⟩
  by_contra! h
  apply not_unboundedNonsolvableSixFactorClass_of_moving_factor_profile a Q hm hG hnm F (fun i => (hF i).2) hD _ hr
  intro i
  have hd := (Finset.dvd_prod_of_mem (fun j => Nat.card (F j)) (Finset.mem_univ i)).trans (moving_socle_product_dvd F hD)
  obtain ⟨hsmall,hbin⟩ := h i hd
  exact ⟨movingSocleOrderFits_of_order_log_window Nat.card_pos hsmall,hbin⟩

end Erdos1160

/-- info: 'Erdos1160.not_unboundedNonsolvableSixFactorClass_of_moving_factor_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_unboundedNonsolvableSixFactorClass_of_moving_factor_profile
