module

public import Erdos1160.OddAbelianSylowFiber
public import Erdos1160.EdgeOddAutCensus
import all Erdos1160.GroupExtensionQuotientCount
public import Erdos1160.OddElementaryRelatorFiberCount
import Erdos1160.RestrictedKernelCount
import all Erdos1160.OddHolomorphCensus
import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.ElementaryOddKernelQuotientCount
import Erdos1160.GroupExtensionCount
import Mathlib.Data.Nat.Log

/-! # The joint image with a nonabelian odd centralizer -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The number of possible odd solvable centralizers fits an integral logarithmic budget. -/
theorem gWith_odd_solvable_le_binary_cubic {w s : ℕ} (ho : Odd w) (hw : w≤2^s) :
    gWith (fun W => Group.IsSolvable W) w ≤ 2^(s^3+2*s) := by
  have hl : 0 ≤ Real.logb 2 w := Real.logb_nonneg (by norm_num) (by exact_mod_cast ho.pos)
  have hu : Real.logb 2 w ≤ s := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast ho.pos),Real.rpow_natCast]
    exact_mod_cast hw
  have h := odd_solvable_count_le_log_cubic_of_relator_fibers oddElementaryRelatorFiberBound ho
  have h' : (gWith (fun W => Group.IsSolvable W) w : ℝ) ≤ (2:ℝ)^(s^3+2*s : ℕ) := by
    rw [←Real.rpow_natCast]
    apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast
    nlinarith only [pow_le_pow_left₀ hl hu 3,hu,show 0≤(s:ℝ)^3 by positivity,show 0≤(s:ℝ) by positivity]
  exact_mod_cast h'

/-- Counting tuples in both actual automorphism groups works for arbitrary finite represented groups. -/
theorem gWith_edgeOddAutImage_le (W : FiniteGrp.{0}) (d R v s : ℕ) (hw : Nat.card W ≤ 2^s) :
    gWith (HasEdgeOddAutImage d R W) v ≤ 2^((d^2+s^2)*R) := by
  let V := Multiplicative (Fin d → ZMod 2)
  let : Finite (MulAut V) := Finite.of_injective (fun f : MulAut V => (f : V → V)) DFunLike.coe_injective
  let : Finite (MulAut W) := Finite.of_injective (fun f : MulAut W => (f : W → W)) DFunLike.coe_injective
  apply (gWith_of_embeds_rank_le (MulAut V × MulAut W) v R).trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.card_prod,pow_add]
  apply Nat.mul_le_mul
  · apply (card_mulAut_le_card_pow_rank V).trans
    have h : Nat.card V=2^d := by
      change Nat.card (Fin d → ZMod 2) = _
      rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
    rw [h,show Group.rank V=d from rank_binary_coordinates _,←pow_mul,←pow_two]
  · apply (card_mulAut_le_card_pow_rank W).trans
    have hr : Group.rank W ≤ s := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      have h := (rank_le_prime_factor_length W).trans (factors_le_log_bits Nat.card_pos)
      exact ((Nat.pow_le_pow_right (by decide) h).trans (Nat.log2_self_le Nat.card_pos.ne')).trans hw
    rw [pow_two,pow_mul]
    exact (Nat.pow_le_pow_left hw _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hr)

/-- Both the represented group and its lift have the specified rank bound. -/
def HasOddCentralizerOver (W : FiniteGrp.{0}) (n d R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  let N := Subgroup.center W
  ∃ T : FiniteGrp.{0}, Nat.card T=n/Nat.card N ∧
    HasEdgeOddAutImage d R W T ∧ HasRankBoundedExtension N T R D

private theorem odd_center_centralizer_fixed_le (W : FiniteGrp.{0}) {n d R s : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (ho : Odd (Nat.card (Subgroup.center W))) (hw : Nat.card W ≤ 2^s) (hk : Nat.card (Subgroup.center W) ∣ n) :
    gWith (HasOddCentralizerOver W n d R) n ≤ 2^((d^2+s^2)*R+(s^2*R+s^3)) := by
  let N := Subgroup.center W
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
  let v := n/Nat.card N
  have hv : Nat.card N*v=n := Nat.mul_div_cancel' hk
  rw [pow_add]
  apply (gWith_by_restricted_kernel_le (HasEdgeOddAutImage d R W)
    (fun T => HasRankBoundedExtension N T R) v n _ ?_ ?_).trans
    (Nat.mul_le_mul_right _ (gWith_edgeOddAutImage_le W d R v s hw))
  · rintro T T' D e ⟨hr,⟨S⟩⟩
    exact ⟨hr,⟨changeQuotient e.symm S⟩⟩
  · intro T hT _
    have h : Nat.card N*Nat.card T=n := by rw [hT,hv]
    have hN : Nat.card N≤2^s := (Nat.le_of_dvd Nat.card_pos (Subgroup.center W).card_subgroup_dvd_card).trans hw
    apply (h ▸ gWith_rankBounded_odd_abelian_extension_le hn hs N T
      ho (dvd_of_eq h)).trans
    apply (Nat.pow_le_pow_left hN _).trans_eq
    rw [←pow_mul]
    congr 1
    ring

def HasOddCentralizerCell (w n d R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ W : FiniteGrp.{0}, Nat.card W=w ∧ Group.IsSolvable W ∧ HasOddCentralizerOver W n d R D

private theorem cell_le {w n d R s : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (hw : w≤2^s) (ho : Odd w) (hwn : w∣n) :
    gWith (HasOddCentralizerCell w n d R) n ≤ 2^(s^3+2*s+((d^2+s^2)*R+(s^2*R+s^3))) := by
  rw [pow_add]
  apply (gWith_by_restricted_kernel_le (fun W => Group.IsSolvable W)
    (fun W => HasOddCentralizerOver W n d R) w n _ ?_ ?_).trans
    (Nat.mul_le_mul_right _ (gWith_odd_solvable_le_binary_cubic ho hw))
  · rintro W W' D e ⟨T,hT,⟨⟨f,hf⟩,hR⟩,hr,⟨S⟩⟩
    let e' := Subgroup.centerCongr e
    let j := (MulEquiv.refl (MulAut (Multiplicative (Fin d → ZMod 2)))).prodCongr (MulAut.congr e.symm)
    exact ⟨T,by simpa only [Nat.card_congr e'.toEquiv] using hT,
      ⟨⟨j.toMonoidHom.comp f,j.injective.comp hf⟩,hR⟩,hr,⟨changeKernel e' S⟩⟩
  · intro W hW _
    have hodd : Odd (Nat.card W) := hW ▸ ho
    exact odd_center_centralizer_fixed_le W hn hs
      (hodd.of_dvd_nat (Subgroup.center W).card_subgroup_dvd_card) (hW ▸ hw)
      ((Subgroup.center W).card_subgroup_dvd_card.trans (hW ▸ hwn))

/-- The centralizer order and Frattini dimension vary in the terminal census. -/
def HasOddCentralizerTerminal (a q R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ w∈q.divisors, ∃ d≤a, HasOddCentralizerCell w (Nat.card D) d R D

theorem gWith_oddCentralizerTerminal_le {a q s R n : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (ho : Odd q) (hqn : q∣n) (hq : q≤2^s) :
    gWith (HasOddCentralizerTerminal a q R) n ≤ 2^(a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3)) := by
  classical
  let C (i : q.divisors × Fin (a+1)) := HasOddCentralizerCell i.1.val n i.2.val R
  have hrow (i : q.divisors × Fin (a+1)) : gWith (C i) n ≤ 2^(s^3+2*s+((a^2+s^2)*R+(s^2*R+s^3))) := by
    have h := (Nat.mem_divisors.mp i.1.property).1
    apply (cell_le hn hs ((Nat.le_of_dvd ho.pos h).trans hq) (ho.of_dvd_nat h) (h.trans hqn)).trans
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

/-- info: 'Erdos1160.gWith_oddCentralizerTerminal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_oddCentralizerTerminal_le
