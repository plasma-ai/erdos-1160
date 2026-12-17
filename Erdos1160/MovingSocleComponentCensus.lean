module

public import Erdos1160.MovingSocleBitWindow
public import Erdos1160.RepeatedSylowTerminalCoverage
import all Erdos1160.OddPrimeActionBudget
import all Erdos1160.BinaryPartProductSocle
import all Erdos1160.ChiefFactorLogBound

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The two order computations bound the simple types and the outer generator tuples. -/
def MovingSocleOrderFits (m s : ℕ) : Prop :=
  rankSylowNormalizerSimpleCensus s ≤ 2^(movingSocleFactorBits m) ∧
    s^s.primeFactorsList.length ≤ 2^(movingSocleFactorBits m)

/-- The regular permutation census alone covers a growing order window. The Sylow census can certify larger orders. -/
theorem movingSocleOrderFits_of_order_log_window {m s : ℕ} (hs : 0 < s)
    (hm : 10000*(s*(s.log2+1)^2) ≤ m) : MovingSocleOrderFits m s := by
  let l := s.log2+1
  have he : s*l^2 ≤ movingSocleFactorBits m := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm 10000] using hm)
  have hl : s.primeFactorsList.length ≤ l := ((Nat.le_log2 hs.ne').mpr (two_pow_primeFactorsList_length_le hs.ne')).trans (Nat.le_succ _)
  have hsl : s ≤ 2^l := Nat.lt_log2_self.le
  have hp : s^s.primeFactorsList.length ≤ 2^(l*l) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hsl _).trans (Nat.pow_le_pow_right (by positivity) hl)
  have hf : s.factorial^s.primeFactorsList.length ≤ 2^(s*l^2) := by
    rw [show s*l^2=l*s*l by ring,pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left ((Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left hsl s)) _).trans
      (Nat.pow_le_pow_right (by positivity) hl)
  have hs2 : l*l ≤ s*l^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_left (l*l) hs
  exact ⟨((rankSylowNormalizerSimpleCensus_le_normalizer s).trans ((sylowNormalizerSimpleCensus_le_coset s).trans
    (sylowCosetSimpleCensus_le_regular s))).trans (hf.trans (Nat.pow_le_pow_right (by decide) he)),
    hp.trans (Nat.pow_le_pow_right (by decide) (hs2.trans he))⟩

theorem moving_socle_product_dvd {D : FiniteGrp.{0}} {k : ℕ} (F : Fin k → FiniteGrp.{0})
    (hD : HasRadicalFreeSocleType (∀ i, F i) D) : (∏ i, Nat.card (F i)) ∣ Nat.card D := by
  obtain ⟨e⟩ := hD.2
  rw [← Nat.card_pi,← Nat.card_congr e.toEquiv]
  exact (socle D).card_subgroup_dvd_card

theorem moving_socle_length_le_odd_height {m n k : ℕ} (s : Fin k → ℕ) (hn : 0 < n) (hnm : n < 2^m)
    (hdiv : (∏ i, s i) ∣ n) (ho : ∀ i, 2 ≤ oddPart (s i)) : k ≤ m-(n.factorization 2+1) := by
  have hprod : 2^k ≤ ∏ i, oddPart (s i) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using Finset.prod_le_prod (s := univ) (fun i _ => ho i)
  obtain ⟨c,hc⟩ := hdiv
  have hd : (∏ i, oddPart (s i)) ∣ oddPart n := by
    rw [← oddPart_finset_prod,hc]
    exact ⟨oddPart c,Nat.ordCompl_mul _ _ 2⟩
  have hh : 2^(n.factorization 2+k) ≤ n := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (hprod.trans (Nat.le_of_dvd (odd_oddPart hn.ne').pos hd))).trans_eq (two_pow_mul_oddPart n)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hh.trans_lt hnm)
  omega

theorem moving_socle_tuple_bits {m d k : ℕ} (s : Fin k → ℕ) (hd : 0 < d) (hdm : d < 2^m)
    (hm : 1000000 ≤ m) (hk : k ≤ m) (hs : ∀ i, 0 < s i) (hdiv : (∏ i, s i) ∣ d)
    (hC : ∀ i, MovingSocleOrderFits m (s i)) :
    socleTupleCostWith (fun r => gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) r) s d ≤
      2^(movingSocleTupleBits k m) := by
  let L := movingSocleFactorBits m
  have htype : (∏ i, gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) (s i)) ≤ 2^(L*k) := by
    rw [pow_mul]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      Finset.prod_le_prod (s := univ) (fun i _ => (gWith_simple_le_rankSylowNormalizerSimpleCensus (s i)).trans (hC i).1)
  have haut : (∏ i, (s i)^(s i).primeFactorsList.length) ≤ 2^(L*k) := by
    rw [pow_mul]
    simpa only [prod_const,card_univ,Fintype.card_fin] using Finset.prod_le_prod (s := univ) (fun i _ => (hC i).2)
  have hfac : k.factorial ≤ 2^(L*k) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (hk.trans (height_le_two_pow_movingSocleFactorBits hm)) k)
  let g := d / ∏ i, s i
  have hpos : 0 < g := Nat.div_pos (Nat.le_of_dvd hd hdiv) (Finset.prod_pos fun i _ => hs i)
  have hv : g.primeFactorsList.length ≤ m :=
    ((Nat.le_log2 hpos.ne').mpr (two_pow_primeFactorsList_length_le hpos.ne')).trans
      ((Nat.log2_lt hpos.ne').mpr ((Nat.div_le_self _ _).trans_lt hdm)).le
  unfold socleTupleCostWith
  calc
    _ ≤ 2^(L*k) * ((2^(L*k))*(2^(L*k)))^g.primeFactorsList.length := Nat.mul_le_mul htype
      (Nat.pow_le_pow_left (Nat.mul_le_mul haut hfac) _)
    _ ≤ 2^(L*k) * ((2^(L*k))*(2^(L*k)))^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hv)
    _ = _ := by rw [← pow_add,← pow_mul,← pow_add]; congr 1; dsimp [L,movingSocleTupleBits]; ring

end Erdos1160
