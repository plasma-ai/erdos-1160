module

public import Erdos1160.NormalSolvableHall
public import Erdos1160.SolvableChiefFactorRecurrence
public import Erdos1160.Hypotheses
import Erdos1160.HigmanBound
import Erdos1160.SolvableChiefFactor
import Erdos1160.OddParts
import Erdos1160.HigmanThirdLayerRankOneUnion
import OddOrder.FeitThompson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Odd normal subgroups on binary-heavy rows -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- A finite group has a normal subgroup of odd order at least five. -/
def HasLargeOddNormalSubgroup (G : FiniteGrp.{0}) : Prop :=
  ∃ R : Subgroup G, R.Normal ∧ Odd (Nat.card R) ∧ 5 ≤ Nat.card R

private theorem normal_solvable_step {d v : ℕ} (hd : 1 < d) :
    gWith (HasNormalSolvable d) (d*v) ≤
      ∑ c ∈ d.divisors.filter IsPrimePow,
        let q := d/c*v
        gWith (HasNormalSolvable (d/c)) q * (q*c^((q.factorization c.minFac+1).choose 2)) := by
  classical
  let D := d.divisors.filter IsPrimePow
  let F (c : D) := HasElementaryChiefFactorWithQuotient (HasNormalSolvable (d/c.val))
    c.val.minFac (c.val.factorization c.val.minFac) (d/c.val*v)
  have hcov : gWith (HasNormalSolvable d) (d*v) ≤ ∑ c : D, gWith (F c) (d*v) := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G hG ⟨R,hR,hsol,hRcard⟩
    let : R.Normal := hR
    let : Group.IsSolvable R := hsol
    have hne : R ≠ ⊥ := by intro h; rw [h,card_bot] at hRcard; omega
    obtain ⟨N,p,r,hN,hNR,_,hmin,hp,hr,hc,he⟩ := exists_minimal_normal_elementary_abelian R hne
    let : N.Normal := hN
    let f := QuotientGroup.mk' N
    have hdiv : p^r ∣ d := hc ▸ hRcard ▸ Subgroup.card_dvd_of_le hNR
    have hh : p^r ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,by omega⟩,
      (isPrimePow_nat_iff _).mpr ⟨p,r,hp,hr,rfl⟩⟩
    have hprod := Subgroup.card_ker_mul_card_range (f.comp R.subtype)
    rw [MonoidHom.range_comp,range_subtype] at hprod
    change Nat.card (f.ker.subgroupOf R) * Nat.card (R.map f) = Nat.card R at hprod
    rw [show f.ker = N from QuotientGroup.ker_mk' N,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNR).toEquiv,hc,hRcard] at hprod
    have him : Nat.card (R.map f) = d/p^r := by
      rw [←hprod,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    have hQ : Nat.card (G ⧸ N) = d/p^r*v := by
      rw [←N.index_eq_card,N.index_eq_card_div,hG,hc,←hprod,mul_assoc,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos _),Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    refine ⟨⟨p^r,hh⟩,?_⟩
    change HasElementaryChiefFactorWithQuotient _ (p^r).minFac ((p^r).factorization (p^r).minFac) _ G
    rw [hp.pow_minFac hr.ne',hp.factorization_pow,Finsupp.single_eq_same]
    exact ⟨N,hN,hQ,⟨R.map f,hR.map f (QuotientGroup.mk'_surjective N),
      Group.isSolvable_of_surjective (f.subgroupMap_surjective R),him⟩,he,hmin⟩
  apply hcov.trans
  rw [← Finset.sum_coe_sort D]
  apply sum_le_sum
  intro c _
  obtain ⟨hcd,hpow⟩ := mem_filter.mp c.property
  have hc := (Nat.mem_divisors.mp hcd).1
  have hp := Nat.minFac_prime hpow.ne_one
  let : Fact c.val.minFac.Prime := ⟨hp⟩
  have hr := hp.factorization_pos_of_dvd hpow.ne_zero (Nat.minFac_dvd c.val)
  have hh := gWith_elementary_chief_factor_with_quotient_le (HasNormalSolvable (d/c.val))
    c.val.minFac (c.val.factorization c.val.minFac) (d/c.val*v) hr
  rw [pow_mul,hpow.minFac_pow_factorization_eq,← mul_assoc,Nat.mul_div_cancel' hc] at hh
  simpa only [F,←pow_mul] using hh

/-- The quotient type is charged once. Every odd chief layer pays for its action, its
Sylow relators, and the choice of its order among the available divisors. -/
theorem gWith_normalSolvable_odd_le {d v m b : ℕ} (hd : Odd d) (hv : 0 < v)
    (hn : d*v ≤ 2^m) (hb : ∀ p : ℕ, p.Prime → p ≠ 2 → (d*v).factorization p ≤ b) :
    gWith (HasNormalSolvable d) (d*v) ≤ g v * (2^(2*m))^d.log2 * d^((b+1).choose 2) := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst d
      have hbase : gWith (HasNormalSolvable 1) v ≤ g v :=
        Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite v)
      simpa using hbase
    have hdpos := hd.pos
    have hd2 : 1 < d := by omega
    let D := d.divisors.filter IsPrimePow
    let B := (b+1).choose 2
    let W := g v * (2^(2*m))^(d.log2-1) * d^B
    have hdlog : 1 ≤ d.log2 := (Nat.le_log2 hdpos.ne').mpr (by simp; omega)
    have hdle : d ≤ 2^m := (Nat.le_mul_of_pos_right _ hv).trans hn
    have hcard : D.card ≤ 2^m :=
      ((card_filter_le _ _).trans (Nat.card_divisors_le_self d)).trans hdle
    apply (normal_solvable_step hd2).trans
    calc
      _ ≤ ∑ _ ∈ D, 2^m*W := by
        apply sum_le_sum
        intro c hc
        obtain ⟨hcd,hpow⟩ := mem_filter.mp hc
        have hdiv := (Nat.mem_divisors.mp hcd).1
        let e := d/c
        have hce : c*e = d := Nat.mul_div_cancel' hdiv
        have hcp := Nat.minFac_prime hpow.ne_one
        have hcn := hpow.ne_zero
        have hc2 : 2 ≤ c := by have := hpow.ne_one; omega
        have hepos : 0 < e := Nat.div_pos (Nat.le_of_dvd hdpos hdiv) (Nat.pos_of_ne_zero hcn)
        have heodd : Odd e := (Nat.odd_mul.mp (hce.symm ▸ hd)).2
        have hclt : e < d := by nlinarith only [hce,hc2,hepos,mul_le_mul_of_nonneg_right hc2 (Nat.zero_le e)]
        have hev : e*v ∣ d*v := ⟨c,(congrArg (·*v) hce.symm).trans (by ring)⟩
        have hevpos : 0 < e*v := Nat.mul_pos hepos hv
        have hevle : e*v ≤ 2^m := (Nat.le_of_dvd (Nat.mul_pos hdpos hv) hev).trans hn
        have hf (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : (e*v).factorization p ≤ b :=
          (((Nat.factorization_le_iff_dvd hevpos.ne' (Nat.mul_pos hdpos hv).ne').mpr hev) p).trans (hb p hp hp2)
        have hp2 : c.minFac ≠ 2 := by
          intro hp
          exact hd.not_two_dvd_nat (hp ▸ (Nat.minFac_dvd c).trans hdiv)
        have hcB : ((e*v).factorization c.minFac + 1).choose 2 ≤ B :=
          Nat.choose_le_choose 2 (Nat.succ_le_succ (hf _ hcp hp2))
        have he2 : e.log2+1 ≤ d.log2 := by
          apply (Nat.le_log2 hdpos.ne').mpr
          rw [pow_succ,← hce,mul_comm _ e]
          exact Nat.mul_le_mul (Nat.log2_self_le hepos.ne') hc2
        have hrow := Nat.mul_le_mul (ih e hclt heodd hevle hf)
          (Nat.mul_le_mul hevle (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hcn) hcB))
        exact hrow.trans (calc
          _ = 2^m*(g v*(2^(2*m))^e.log2*d^B) := by rw [← hce,mul_pow]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega : e.log2 ≤ d.log2-1)))))
      _ = D.card * (2^m*W) := by simp
      _ ≤ 2^m*(2^m*W) := Nat.mul_le_mul_right _ hcard
      _ = _ := by
        dsimp [W,B]
        have he : d.log2-1+1 = d.log2 := by omega
        conv_rhs => rw [←he,pow_succ]
        rw [two_mul m,pow_add]
        ring

private theorem odd_normal_chief_gap {m k z b : ℕ} (hm : 1024 ≤ m) (hk : 2 ≤ k)
    (hkz : k+z=m) (hz : 5*m ≤ 7*z) (hb : 7*b ≤ 2*m) :
    higmanExponent (z+1) + (2*m*k + (k+1)*((b+1).choose 2) + 3*m : ℕ) ≤ higmanExponent m := by
  have hm' : (1024:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have he : (k:ℝ)+z=m := by exact_mod_cast hkz
  have hz' : 5*(m:ℝ) ≤ 7*z := by exact_mod_cast hz
  have hb' : 10*((b:ℝ)+1) ≤ 3*m := by exact_mod_cast (show 10*(b+1) ≤ 3*m by omega)
  let t : ℝ := z+1
  let x : ℝ := k-1
  have ht : 2*(m:ℝ) ≤ 3*t := by dsimp [t]; linarith
  have hxm : 0 ≤ x := by dsimp [x]; linarith
  have htm : t ≤ m := by dsimp [t]; linarith
  have htpos : 0 ≤ t := by dsimp [t]; positivity
  have hsq : (m:ℝ)^2*2 ≤ (m:ℝ)^2+m*t+t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 3*t+2*m by positivity),
      mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (α := ℝ) m),sq_nonneg (m:ℝ)]
  have hdel : x*(4*(m:ℝ)^2/27-8*m/9) ≤ higmanExponent m-higmanExponent (z+1) := by
    have hstep : (m:ℝ)-t=x := by dsimp [t,x]; linarith
    unfold higmanExponent
    push_cast
    change _ ≤ _ - (2/27*t^3-4/9*t^2+2/9*t-2)
    have id : (m:ℝ)^3-t^3 = x*(m^2+m*t+t^2) := by rw [←hstep]; ring
    have id' : (m:ℝ)^2-t^2 = x*(m+t) := by rw [←hstep]; ring
    nlinarith only [id,id',hstep,mul_le_mul_of_nonneg_left hsq hxm,
      mul_le_mul_of_nonneg_left htm hxm,hxm]
  have hB : (((b+1).choose 2 : ℕ) : ℝ) ≤ 9*(m:ℝ)^2/200 := by
    rw [Nat.cast_choose_two]
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb') (show (0:ℝ) ≤ 3*m+10*((b:ℝ)+1) by positivity),
      Nat.cast_nonneg (α := ℝ) b]
  have hxk : (k:ℝ)+1 ≤ 3*x := by dsimp [x]; linarith
  have hl : 2*(m:ℝ)*k+3*m ≤ 7*m*x := by
    dsimp [x]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk') (Nat.cast_nonneg (α := ℝ) m)]
  have hnum : 7*(m:ℝ)+3*(9*m^2/200) ≤ 4*m^2/27-8*m/9 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) m]
  have hB' := (mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ k+1 by positivity)).trans
    (mul_le_mul_of_nonneg_right hxk (show (0:ℝ) ≤ 9*m^2/200 by positivity))
  push_cast
  nlinarith only [hdel,hl,hB',mul_le_mul_of_nonneg_left hnum hxm]

private theorem scaled_normalSolvable_odd_le {d v m M C L : ℕ} (hd : Odd d) (hd5 : 5 ≤ d)
    (hv : 0 < v) (hn : d*v < 2^m) (ha : 5*m ≤ 7*(d*v).factorization 2)
    (hm : 1024 ≤ m) (hM : 7*M ≤ 5*m) (hL : L*C ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound M C) :
    L*2^(2*m)*gWith (HasNormalSolvable d) (d*v) ≤ g (2^m) := by
  let n := d*v
  let a := n.factorization 2
  let b := m-a
  let k := d.log2
  let z := m-k
  let B := (b+1).choose 2
  have hnpos : 0<n := Nat.mul_pos hd.pos hv
  have hnp : 2^a*oddPart n = n := two_pow_mul_oddPart n
  have hoddpos := (odd_oddPart hnpos.ne').pos
  have ham : a < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.le_mul_of_pos_right _ hoddpos).trans_eq hnp).trans_lt hn)
  have hab : a+b=m := by dsimp [b]; omega
  have hob : oddPart n < 2^b := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
    rwa [hnp,←pow_add,hab]
  have hdodd : d ∣ oddPart n := ((Nat.coprime_two_right.mpr hd).pow_right a).dvd_of_dvd_mul_left
    (hnp.symm ▸ (dvd_mul_right d v))
  have hkb : k < b := (Nat.log2_lt hd.pos.ne').mpr
    ((Nat.le_of_dvd hoddpos hdodd).trans_lt hob)
  have hk : 2 ≤ k := (Nat.le_log2 hd.pos.ne').mpr (by simp; omega)
  have hkz : k+z=m := by dsimp [z]; omega
  have ha' : 5*m ≤ 7*a := ha
  have hbf (p : ℕ) (hpr : p.Prime) (hp2 : p ≠ 2) : n.factorization p ≤ b := by
    have hdiv : p^n.factorization p ∣ oddPart n :=
      ((Nat.coprime_two_right.mpr (hpr.odd_of_ne_two hp2)).pow_left _ |>.pow_right a).dvd_of_dvd_mul_left
        (hnp.symm ▸ Nat.ordProj_dvd n p)
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hpr.two_le _).trans_lt ((Nat.le_of_dvd hoddpos hdiv).trans_lt hob))).le
  have hvz : v < 2^z := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    rw [←pow_add,hkz]
    exact (Nat.mul_le_mul_right _ (Nat.log2_self_le hd.pos.ne')).trans_lt hn
  have hg := hp z (by omega) (by omega) v hv hvz
  let e := 2*m*k+(k+1)*B
  have hraw := gWith_normalSolvable_odd_le hd hv hn.le hbf
  have hcount : gWith (HasNormalSolvable d) n ≤ g (2^z)*2^e := by
    apply hraw.trans
    calc
      _ ≤ g (2^z)*(2^(2*m))^k*(2^(k+1))^B := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ hg) (Nat.pow_le_pow_left (Nat.lt_log2_self (n := d)).le _)
      _ = _ := by dsimp [e]; rw [←pow_mul,←pow_mul,pow_add]; ring
  have hzpow := hpower z (by omega)
  have hLR : (L:ℝ)*C ≤ (2:ℝ)^m := by exact_mod_cast hL
  have hrow : (L:ℝ)*2^(2*m)*(gWith (HasNormalSolvable d) n : ℝ) ≤ g (2^m) := by
    calc
      _ ≤ (L:ℝ)*2^(2*m)*((C*(2:ℝ)^(higmanExponent (z+1)-(z:ℝ)))*2^e) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (show (gWith (HasNormalSolvable d) n : ℝ) ≤ (g (2^z) : ℝ)*2^e by exact_mod_cast hcount).trans
          (mul_le_mul_of_nonneg_right hzpow (by positivity))
      _ = ((L:ℝ)*C)*2^(2*m)*(2:ℝ)^(higmanExponent (z+1)-(z:ℝ))*2^e := by ring
      _ ≤ (2:ℝ)^m*2^(2*m)*(2:ℝ)^(higmanExponent (z+1)-(z:ℝ))*2^e := by gcongr
      _ = (2:ℝ)^(higmanExponent (z+1)-(z:ℝ)+(e+3*m : ℕ)) := by
        simp only [←Real.rpow_natCast (2:ℝ),←Real.rpow_add (by norm_num : 0 < (2:ℝ))]
        congr 1
        push_cast
        ring
      _ ≤ (2:ℝ)^higmanExponent m := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact (by linarith only [Nat.cast_nonneg (α := ℝ) z] :
          higmanExponent (z+1)-(z:ℝ)+(e+3*m : ℕ) ≤ higmanExponent (z+1)+(e+3*m : ℕ)).trans
          (odd_normal_chief_gap hm hk hkz (by omega) (by omega : 7*b ≤ 2*m))
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hrow

open Classical in
/-- On binary-heavy rows the normal odd subgroup need only have order at least five.
The quotient is arbitrary and the power upper bound can start at a later exponent. -/
theorem mul_sum_largeOddNormalSubgroup_binary_heavy_le {m M C L : ℕ}
    (hm : 1024 ≤ m) (hM : 7*M ≤ 5*m) (hL : L*C ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound M C) :
    L*(∑ n ∈ Ico 1 (2^m) with 5*m ≤ 7*n.factorization 2, gWith HasLargeOddNormalSubgroup n) ≤
      g (2^m) := by
  classical
  let I := (Ico 1 (2^m)).filter fun n => 5*m ≤ 7*n.factorization 2
  have hrow (n : ℕ) (hn : n ∈ I) :
      L*2^(2*m)*gWith HasLargeOddNormalSubgroup n ≤ 2^m*g (2^m) := by
    obtain ⟨hn',ha⟩ := mem_filter.mp hn
    obtain ⟨hnpos,hnm⟩ := mem_Ico.mp hn'
    let D := n.divisors.filter (fun d => Odd d ∧ 5 ≤ d)
    have hcov : gWith HasLargeOddNormalSubgroup n ≤ ∑ d : D, gWith (HasNormalSolvable d.val) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro G hG ⟨R,hR,ho,h5⟩
      have hd : Nat.card R ∣ n := hG ▸ R.card_subgroup_dvd_card
      exact ⟨⟨Nat.card R,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,ho,h5⟩⟩,
        R,hR,OddOrder.feitThompson ho,rfl⟩
    have hcard : D.card ≤ 2^m := ((card_filter_le _ _).trans (Nat.card_divisors_le_self n)).trans hnm.le
    calc
      _ ≤ L*2^(2*m)*∑ d : D, gWith (HasNormalSolvable d.val) n := Nat.mul_le_mul_left _ hcov
      _ = ∑ d : D, L*2^(2*m)*gWith (HasNormalSolvable d.val) n := mul_sum ..
      _ ≤ ∑ _ : D, g (2^m) := by
        apply sum_le_sum
        intro d _
        obtain ⟨hdiv,ho,h5⟩ := mem_filter.mp d.property
        obtain ⟨v,hv⟩ := (Nat.mem_divisors.mp hdiv).1
        have hvpos : 0<v := by
          apply Nat.pos_of_ne_zero
          rintro rfl
          rw [mul_zero] at hv
          omega
        rw [hv]
        exact scaled_normalSolvable_odd_le ho h5 hvpos (hv ▸ hnm) (hv ▸ ha) hm hM hL hp hpower
      _ = D.card*g (2^m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hi : I.card ≤ 2^m := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2^(2*m)) _ (Nat.two_pow_pos _)
  calc
    _ = ∑ n ∈ I,L*2^(2*m)*gWith HasLargeOddNormalSubgroup n := by rw [←mul_sum]; ring
    _ ≤ ∑ _ ∈ I,2^m*g (2^m) := sum_le_sum hrow
    _ = I.card*(2^m*g (2^m)) := by simp
    _ ≤ 2^m*(2^m*g (2^m)) := Nat.mul_le_mul_right _ hi
    _ = _ := by rw [two_mul m,pow_add,mul_assoc]

end Erdos1160

/-- info: 'Erdos1160.mul_sum_largeOddNormalSubgroup_binary_heavy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_largeOddNormalSubgroup_binary_heavy_le
