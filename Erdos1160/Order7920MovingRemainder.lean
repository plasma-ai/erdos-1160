module

public import Erdos1160.RepeatedSylowTerminalCoverage
public import Erdos1160.Order7920SocleProfile
public import Erdos1160.EventualUnboundedOddPartSolution

@[expose] public section

namespace Erdos1160

/-- At every sufficiently large dyadic height the unrestricted moving remainder omits
all solvable-radical extensions of all radical-free groups with order-7920 simple factors. -/
theorem not_unboundedNonsolvableSixFactorClass_of_order7920_product_socle
    {G : FiniteGrp.{0}} {m n : ℕ} (a : ℕ → ℕ) (Q : ℕ) (hm : 100000 ≤ m)
    (hG : Nat.card G = n) (hnm : n < 2^m)
    (hD : HasOrder7920ProductSocle (FiniteGrp.of (G ⧸ solvableRadical G))) :
    ¬ unboundedNonsolvableSixFactorClass a Q m n G := by
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  obtain ⟨j,hP⟩ := hD
  obtain ⟨F,hF,hR⟩ := hP
  have hprofile : HasProductSocleProfile (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S)
      (fun _ : Fin (j+1) => 7920) D := ⟨F,hF,hR⟩
  let : ∀ i, IsSimpleGroup (F i) := fun i => (hF i).2.1
  have hn : 0 < n := hG ▸ Nat.card_pos
  have hdn : Nat.card D ∣ n := hG ▸ (solvableRadical G).card_quotient_dvd_card
  have hdlt : Nat.card D < 2^m := (Nat.le_of_dvd hn hdn).trans_lt hnm
  have hi := (order7920_socle_order_dvd F (fun i => (hF i).1) hR).trans hdn
  obtain ⟨hk,ht⟩ := order7920_count_height hn hnm hi
  rintro ⟨⟨⟨_,_,_,hlight⟩,hhigh⟩,hodd,_,_⟩
  by_cases hrow : 7*n.factorization 2 ≤ 5*m
  · have hc := lowCostSocleProfile_of_order7920 hdlt hprofile (order7920SocleBits_light hm hk)
    exact hlight ⟨hrow,1,hc⟩
  · have ha := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((Nat.ordProj_le 2 hn.ne').trans_lt hnm)
    have hh : 5*m < 7*n.factorization 2 := by omega
    have hc := lowCostSocleProfile_of_order7920 hdlt hprofile (order7920SocleBits_high hm ha hh ht)
    have hbits := (Nat.le_log2 (odd_oddPart hn.ne').pos.ne').mpr ((le_max_right Q _).trans hodd.le)
    exact hhigh ⟨⟨hbits,hh⟩,eventualHighSixFactorClass_of_repeated_sylow_profile a hG hnm F
      (fun i => (hF i).2.2) hR (fun i => repeated_sylow_binary_budget_7920 (hF i).1) hc⟩

end Erdos1160

/-- info: 'Erdos1160.not_unboundedNonsolvableSixFactorClass_of_order7920_product_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_unboundedNonsolvableSixFactorClass_of_order7920_product_socle
