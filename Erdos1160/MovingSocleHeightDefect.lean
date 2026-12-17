module

public import Erdos1160.MovingSocleComponentCoverage
import all Erdos1160.MovingSocleComponentCoverage
import all Erdos1160.ChiefFactorLogBound

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- If every order fits the moving census, survival forces a high row and
a component exceeding its share of the actual binary core allowance. -/
theorem moving_factor_defect_of_unboundedNonsolvableSixFactorClass
    {G : FiniteGrp.{0}} {m n j : ℕ} {a : ℕ → ℕ} {Q : ℕ} (hm : 1000000 ≤ m)
    (hG : Nat.card G = n) (hnm : n < 2^m) (hr : unboundedNonsolvableSixFactorClass a Q m n G)
    (F : Fin (j+1) → FiniteGrp.{0}) [∀ i, IsSimpleGroup (F i)] (hN : ∀ i, ¬ IsMulCommutative (F i))
    (hD : HasRadicalFreeSocleType (∀ i, F i) (FiniteGrp.of (G ⧸ solvableRadical G))) :
    (∃ i, ¬ MovingSocleOrderFits m (Nat.card (F i))) ∨
      (5*m < 7*n.factorization 2 ∧ ∃ i,
        2^((highSocleCoreCutoff (n.factorization 2) m - (2*(oddPart n).log2+1))/(j+1)) * oddPart (Nat.card (F i))^2 <
          2*ordProj[2] (Nat.card (F i))*ordProj[2] (Nat.card (OuterAutomorphismGroup (F i)))) := by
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
  by_cases hfits : ∀ i, MovingSocleOrderFits m (s i)
  case neg => exact Or.inl (Classical.not_forall.mp hfits)
  right
  have hw := moving_socle_tuple_bits s Nat.card_pos hdm hm hkm hs hd hfits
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
  obtain ⟨⟨⟨_,_,_,hlight⟩,hhigh⟩,hodd,_,_⟩ := hr
  have hh : 5*m < 7*n.factorization 2 := by
    by_contra! hl
    exact hlight ⟨hl,1,hcheap _ (movingSocleTupleBits_light hm hkm)⟩
  refine ⟨hh,?_⟩
  by_contra! hcharge
  have ha := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((Nat.ordProj_le 2 hn.ne').trans_lt hnm)
  have hbits := (Nat.le_log2 (odd_oddPart hn.ne').pos.ne').mpr ((le_max_right Q _).trans hodd.le)
  let U := highSocleCoreCutoff (n.factorization 2) m
  let W := U-(2*(oddPart n).log2+1)
  have hdy : 2^(n.factorization 2)*oddPart n < 2^m := by rw [two_pow_mul_oddPart]; exact hnm
  have hcut : 2*(oddPart n).log2+1 ≤ U := small_core_cutoff_le_highSocleCoreCutoff (odd_oddPart hn.ne').pos hdy
  have hle : 2*(oddPart n).log2+1+(j+1)*(W/(j+1)) ≤ U := by
    exact (Nat.add_le_add_left (Nat.mul_div_le W (j+1)) _).trans_eq (Nat.add_sub_of_le hcut)
  have hbin := binaryPart_le_of_factorwise_socle_allowance (z := W/(j+1)) F hN D hD hcharge
  have hcore := hasSmallTwoPartCoreQuotient_of_terminal_binary_allowance hG hle hbin
  exact hhigh ⟨⟨hbits,hh⟩,Or.inr (Or.inr (Or.inl ⟨hcore,hcheap _ (movingSocleTupleBits_high hm ha hh hk)⟩))⟩

end Erdos1160

/-- info: 'Erdos1160.moving_factor_defect_of_unboundedNonsolvableSixFactorClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.moving_factor_defect_of_unboundedNonsolvableSixFactorClass
