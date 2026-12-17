module

public import Erdos1160.OddRadicalFixedQuotientCensus
public import Erdos1160.GrowingSectionCentralizerCubic
import all Erdos1160.OddRadicalFixedQuotientCensus
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OddHolomorphCensus
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.RestrictedKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith

/-! # A shared census for the odd subgroup and its centralizer quotient -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The odd solvable census uses at most half the cubic term at this scale. -/
theorem gWith_odd_solvable_le_half_cubic {w s : ℕ} (ho : Odd w) (hw : w≤2^s) (hs : 24≤s) :
    gWith (fun H => Group.IsSolvable H) w ≤ 2^(s^3/2+2*s) := by
  have hl : 0 ≤ Real.logb 2 w := Real.logb_nonneg (by norm_num) (by exact_mod_cast ho.pos)
  have hu : Real.logb 2 w ≤ s := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast ho.pos),Real.rpow_natCast]
    exact_mod_cast hw
  have hc := Nat.pow_le_pow_left hs 3
  have hdiv : s^3 ≤ 3*(s^3/2) := by omega
  have hdivR : (s:ℝ)^3 ≤ 3*((s^3/2 : ℕ):ℝ) := by exact_mod_cast hdiv
  have h := odd_solvable_count_le_log_cubic_of_relator_fibers oddElementaryRelatorFiberBound ho
  have h' : (gWith (fun H => Group.IsSolvable H) w : ℝ) ≤ (2:ℝ)^(s^3/2+2*s : ℕ) := by
    rw [←Real.rpow_natCast]
    apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast
    nlinarith only [pow_le_pow_left₀ hl hu 3,hu,hdivR,Nat.cast_nonneg (α := ℝ) (s^3/2),
      Nat.cast_nonneg (α := ℝ) s]
  exact_mod_cast h'

/-- Summing over all quotient orders and types fits the other half of the cubic term. -/
theorem growing_quotient_type_budget {s x : ℕ} (hs : 24≤s) (hx : 2*x≤s) :
    s^3/2+(x^3+3*x) ≤ s^3 := by
  have h₁ := Nat.pow_le_pow_left hx 3
  have h₃ := Nat.pow_le_pow_left hs 2
  have h₄ := Nat.mul_le_mul_left s h₃
  have hdiv : 2*(s^3/2) ≤ s^3 := by omega
  nlinarith only [h₁,h₄,hdiv,hx]

/-- The two type censuses and the choice of the quotient order share the existing allowance. -/
theorem gWith_odd_mul_sum_growingSocle_le {w s x : ℕ} (ho : Odd w) (hw : w≤2^s)
    (hs : 24≤s) (hx : 12≤x) (hxs : 2*x≤s) :
    gWith (fun H => Group.IsSolvable H) w * (∑ v ∈ Icc 1 (2^x),
      gWith (HasRadicalSocleOrdersIn (fun r => 3*(r*r.primeFactorsList.length)≤x^2)) v) ≤
        2^(s^3+2*s) := by
  have hsum : (∑ v ∈ Icc 1 (2^x), gWith (HasRadicalSocleOrdersIn
      (fun r => 3*(r*r.primeFactorsList.length)≤x^2)) v) ≤ 2^(x^3+3*x) := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 (2^x : ℕ), (2 : ℕ)^(x^3+2*x) := sum_le_sum fun v hv =>
        gWith_growingRegularSocle_le_binary_cubic (mem_Icc.mp hv).1 (mem_Icc.mp hv).2 hx
      _ = _ := by
        have he : x+(x^3+2*x)=x^3+3*x := by omega
        simp [←pow_add,he]
  apply (Nat.mul_le_mul (gWith_odd_solvable_le_half_cubic ho hw hs) hsum).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := growing_quotient_type_budget hs hxs; omega)

/-- The smaller quotient uses at most one third of the squared action allowance. -/
theorem growing_quotient_aut_budget (L : FiniteGrp.{0}) {s x : ℕ} (hL : Nat.card L≤2^x) (hx : 2*x≤s) :
    3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2 := by
  have hr : Group.rank L ≤ x := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have h := (rank_le_prime_factor_length L).trans (factors_le_log_bits Nat.card_pos)
    exact ((Nat.pow_le_pow_right (by decide) h).trans (Nat.log2_self_le Nat.card_pos.ne')).trans hL
  have hA : Nat.card (MulAut L) ≤ 2^(x^2) := by
    rw [pow_two,pow_mul]
    exact (card_mulAut_le_card_pow_rank L).trans
      ((Nat.pow_le_pow_left hL _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hr))
  have hc := Nat.clog_le_of_le_pow hA
  nlinarith only [hc,Nat.pow_le_pow_left hx 2]

abbrev GrowingQuotientSocle (x : ℕ) :=
  HasRadicalSocleOrdersIn (fun r => 3*(r*r.primeFactorsList.length)≤x^2)

def HasOddRadicalGrowingOver (H : FiniteGrp.{0}) (x n d R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ v ∈ Icc 1 (2^x), ∃ L : FiniteGrp.{0}, Nat.card L = v ∧ GrowingQuotientSocle x L ∧
    HasOddRadicalFixedOver L H n d R D

def HasOddRadicalGrowingCell (w x n d R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ H : FiniteGrp.{0}, Nat.card H=w ∧ Group.IsSolvable H ∧ HasOddRadicalGrowingOver H x n d R D

private theorem growing_over_le (H : FiniteGrp.{0}) {n s x d R : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (ho : Odd (Nat.card H)) (hh : Nat.card H≤2^s) (hk : Nat.card (Subgroup.center H) ∣ n)
    (hx : 2*x≤s) :
    gWith (HasOddRadicalGrowingOver H x n d R) n ≤
      (∑ v ∈ Icc 1 (2^x), gWith (GrowingQuotientSocle x) v) * 2^((d^2+s^2)*R+(s^2*R+s^3)) := by
  classical
  let V := Icc 1 (2^x : ℕ)
  let A (v : V) (D : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0}, Nat.card L=v.val ∧
    GrowingQuotientSocle x L ∧ HasOddRadicalFixedOver L H n d R D
  have hv (v : V) : gWith (A v) n ≤ gWith (GrowingQuotientSocle x) v.val * 2^((d^2+s^2)*R+(s^2*R+s^3)) := by
    apply gWith_by_restricted_kernel_le (GrowingQuotientSocle x)
      (fun L => HasOddRadicalFixedOver L H n d R)
    · rintro L L' D e ⟨T,hT,⟨⟨f,hf⟩,hR⟩,hr,hE⟩
      let j := (MulEquiv.refl (MulAut (Multiplicative (Fin d → ZMod 2)))).prodCongr
        ((MulEquiv.refl (MulAut H)).prodCongr (MulAut.congr e.symm))
      exact ⟨T,hT,⟨⟨j.toMonoidHom.comp f,j.injective.comp hf⟩,hR⟩,hr,hE⟩
    · intro L hL _
      apply fixed_le L H hn hs ho hh hk
      exact growing_quotient_aut_budget L (hL ▸ (mem_Icc.mp v.property).2) hx
  calc
    _ ≤ ∑ v : V, gWith (A v) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D _ ⟨v,hv,L,hL,hS,hF⟩
      exact ⟨⟨v,hv⟩,L,hL,hS,hF⟩
    _ ≤ ∑ v : V, gWith (GrowingQuotientSocle x) v.val * 2^((d^2+s^2)*R+(s^2*R+s^3)) :=
      sum_le_sum fun v _ => hv v
    _ = _ := by rw [← Finset.sum_mul,Finset.sum_coe_sort V]

private theorem growing_cell_le {w x n d R s : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (hw : w≤2^s) (ho : Odd w) (hwn : w∣n) (hscale : 24≤s) (hx : 12≤x) (hxs : 2*x≤s) :
    gWith (HasOddRadicalGrowingCell w x n d R) n ≤ 2^(s^3+2*s+((d^2+s^2)*R+(s^2*R+s^3))) := by
  let B := 2^((d^2+s^2)*R+(s^2*R+s^3))
  let c := ∑ v ∈ Icc 1 (2^x), gWith (GrowingQuotientSocle x) v
  have h : gWith (HasOddRadicalGrowingCell w x n d R) n ≤
      gWith (fun H => Group.IsSolvable H) w * (c*B) := by
    apply gWith_by_restricted_kernel_le (fun H => Group.IsSolvable H) (fun H => HasOddRadicalGrowingOver H x n d R)
    · rintro H H' D e ⟨v,hv,L,hL,hsoc,T,hT,⟨⟨f,hf⟩,hR⟩,hr,⟨S⟩⟩
      let e' := Subgroup.centerCongr e
      let j := (MulEquiv.refl (MulAut (Multiplicative (Fin d → ZMod 2)))).prodCongr
        ((MulAut.congr e.symm).prodCongr (MulEquiv.refl (MulAut L)))
      exact ⟨v,hv,L,hL,hsoc,T,by simpa only [Nat.card_congr e'.toEquiv] using hT,
        ⟨⟨j.toMonoidHom.comp f,j.injective.comp hf⟩,hR⟩,hr,⟨changeKernel e' S⟩⟩
    · intro H hH _
      exact growing_over_le H hn hs (hH ▸ ho) (hH ▸ hw)
        ((Subgroup.center H).card_subgroup_dvd_card.trans (hH ▸ hwn)) hxs
  rw [← Nat.mul_assoc] at h
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul_right B (gWith_odd_mul_sum_growingSocle_le ho hw hscale hx hxs))

def HasOddRadicalGrowingTerminal (a q x R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ w∈q.divisors, ∃ d≤a, HasOddRadicalGrowingCell w x (Nat.card D) d R D

theorem gWith_oddRadicalGrowingTerminal_le {a q s x R n : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (ho : Odd q) (hqn : q∣n) (hq : q≤2^s)
    (hscale : 24≤s) (hx : 12≤x) (hxs : 2*x≤s) :
    gWith (HasOddRadicalGrowingTerminal a q x R) n ≤ 2^(a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3)) := by
  classical
  let C (i : q.divisors × Fin (a+1)) := HasOddRadicalGrowingCell i.1.val x n i.2.val R
  have hrow (i : q.divisors × Fin (a+1)) : gWith (C i) n ≤ 2^(s^3+2*s+((a^2+s^2)*R+(s^2*R+s^3))) := by
    have h := (Nat.mem_divisors.mp i.1.property).1
    apply (growing_cell_le hn hs ((Nat.le_of_dvd ho.pos h).trans hq) (ho.of_dvd_nat h) (h.trans hqn) hscale hx hxs).trans
    exact Nat.pow_le_pow_right (by decide) (by gcongr; omega)
  have hdiv : q.divisors.card ≤ q := by
    have hh : q.divisors ⊆ Icc 1 q := by
      intro w hw
      have h := (Nat.mem_divisors.mp hw).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h ho.pos,Nat.le_of_dvd ho.pos h⟩
    simpa using card_le_card hh
  calc
    _ ≤ ∑ i, gWith (C i) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D hD ⟨w,hw,d,hd,h⟩
      exact ⟨(⟨w,hw⟩,⟨d,by omega⟩),by simpa only [C,hD] using h⟩
    _ ≤ ∑ _ : q.divisors × Fin (a+1), 2^(s^3+2*s+((a^2+s^2)*R+(s^2*R+s^3))) := sum_le_sum fun i _ => hrow i
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,nsmul_eq_mul]
      apply (Nat.mul_le_mul (Nat.mul_le_mul (hdiv.trans hq) (Nat.lt_two_pow_self (n:=a))) (le_refl _)).trans_eq
      simp only [←pow_add]
      congr 1
      omega

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_mul_sum_growingSocle_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_mul_sum_growingSocle_le

/-- info: 'Erdos1160.gWith_oddRadicalGrowingTerminal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_oddRadicalGrowingTerminal_le
