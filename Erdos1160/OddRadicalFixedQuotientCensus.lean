module

public import Erdos1160.EdgeOddCentralizerCensus
import all Erdos1160.ChiefFactorLogBound
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.RestrictedKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith

/-! # Counting terminal groups with a fixed quotient of the odd radical centralizer -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Odd order saves one third of the ambient binary rank bound. -/
theorem three_mul_rank_le_two_mul_of_odd (H : FiniteGrp.{0}) {s : ℕ}
    (ho : Odd (Nat.card H)) (hh : Nat.card H ≤ 2^s) : 3*Group.rank H ≤ 2*s := by
  have hlen := primeFactorsList_length_le_odd_log ho
  have hrank : (Group.rank H : ℝ) ≤ (Nat.card H).primeFactorsList.length := by
    exact_mod_cast rank_le_prime_factor_length H
  have hlog : Real.logb 2 (Nat.card H) ≤ s := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (Nat.card_pos (α := H))),
      Real.rpow_natCast]
    exact_mod_cast hh
  have h : 3*(Group.rank H : ℝ) ≤ 2*s := by linarith only [hlen, hrank, hlog]
  exact_mod_cast h

/-- Two automorphism groups share one square logarithmic allowance. -/
theorem card_odd_fixed_mulAut_prod_le (H L : FiniteGrp.{0}) {s : ℕ}
    (ho : Odd (Nat.card H)) (hh : Nat.card H ≤ 2^s)
    (hL : 3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2) :
    Nat.card (MulAut H) * Nat.card (MulAut L) ≤ 2^(s^2) := by
  let l := Nat.clog 2 (Nat.card (MulAut L))
  have h₁ := three_mul_rank_le_two_mul_of_odd H ho hh
  have h₂ := Nat.mul_le_mul_left s h₁
  have h₃ : s*Group.rank H+l ≤ s^2 := by
    change 3*l ≤ s^2 at hL
    nlinarith only [h₂,hL]
  calc
    _ ≤ (2^s)^(Group.rank H)*2^l := Nat.mul_le_mul
      ((card_mulAut_le_card_pow_rank H).trans (Nat.pow_le_pow_left hh _))
      (Nat.le_pow_clog (by decide : 1<2) _)
    _ = 2^(s*Group.rank H+l) := by rw [pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h₃

def HasOddRadicalFixedImage (L H : FiniteGrp.{0}) (d R : ℕ) (T : FiniteGrp.{0}) : Prop :=
  (∃ f : T →* MulAut (Multiplicative (Fin d → ZMod 2)) × (MulAut H × MulAut L),
    Function.Injective f) ∧ Group.rank T ≤ R

theorem gWith_oddRadicalFixedImage_le (L H : FiniteGrp.{0}) {s : ℕ} (d R v : ℕ)
    (ho : Odd (Nat.card H)) (hh : Nat.card H ≤ 2^s)
    (hL : 3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2) :
    gWith (HasOddRadicalFixedImage L H d R) v ≤ 2^((d^2+s^2)*R) := by
  let V := Multiplicative (Fin d → ZMod 2)
  let : Finite (MulAut V) := Finite.of_injective (fun f : MulAut V => (f : V → V)) DFunLike.coe_injective
  let : Finite (MulAut H) := Finite.of_injective (fun f : MulAut H => (f : H → H)) DFunLike.coe_injective
  let : Finite (MulAut L) := Finite.of_injective (fun f : MulAut L => (f : L → L)) DFunLike.coe_injective
  apply (gWith_of_embeds_rank_le (MulAut V × (MulAut H × MulAut L)) v R).trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.card_prod,Nat.card_prod,pow_add]
  apply Nat.mul_le_mul ?_ (card_odd_fixed_mulAut_prod_le H L ho hh hL)
  apply (card_mulAut_le_card_pow_rank V).trans
  have h : Nat.card V=2^d := by
    change Nat.card (Fin d → ZMod 2) = _
    rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  rw [h,show Group.rank V=d from rank_binary_coordinates _,←pow_mul,←pow_two]

/-- Both the represented group and its lift have the specified rank bound. -/
def HasOddRadicalFixedOver (L W : FiniteGrp.{0}) (n d R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  let N := Subgroup.center W
  ∃ T : FiniteGrp.{0}, Nat.card T=n/Nat.card N ∧
    HasOddRadicalFixedImage L W d R T ∧ HasRankBoundedExtension N T R D

private theorem fixed_le (L W : FiniteGrp.{0}) {n d R s : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (ho : Odd (Nat.card W)) (hw : Nat.card W ≤ 2^s) (hk : Nat.card (Subgroup.center W) ∣ n)
    (hL : 3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2) :
    gWith (HasOddRadicalFixedOver L W n d R) n ≤ 2^((d^2+s^2)*R+(s^2*R+s^3)) := by
  let N := Subgroup.center W
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
  let v := n/Nat.card N
  have hv : Nat.card N*v=n := Nat.mul_div_cancel' hk
  rw [pow_add]
  apply (gWith_by_restricted_kernel_le (HasOddRadicalFixedImage L W d R)
    (fun T => HasRankBoundedExtension N T R) v n _ ?_ ?_).trans
    (Nat.mul_le_mul_right _ (gWith_oddRadicalFixedImage_le L W d R v ho hw hL))
  · rintro T T' D e ⟨hr,⟨S⟩⟩
    exact ⟨hr,⟨changeQuotient e.symm S⟩⟩
  · intro T hT _
    have h : Nat.card N*Nat.card T=n := by rw [hT,hv]
    have hN : Nat.card N≤2^s := (Nat.le_of_dvd Nat.card_pos (Subgroup.center W).card_subgroup_dvd_card).trans hw
    apply (h ▸ gWith_rankBounded_odd_abelian_extension_le hn hs N T
      (ho.of_dvd_nat (Subgroup.center W).card_subgroup_dvd_card) (dvd_of_eq h)).trans
    apply (Nat.pow_le_pow_left hN _).trans_eq
    rw [←pow_mul]
    congr 1
    ring

def HasOddRadicalFixedCell (L : FiniteGrp.{0}) (w n d R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ W : FiniteGrp.{0}, Nat.card W=w ∧ Group.IsSolvable W ∧ HasOddRadicalFixedOver L W n d R D

private theorem cell_le (L : FiniteGrp.{0}) {w n d R s : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (hw : w≤2^s) (ho : Odd w) (hwn : w∣n)
    (hL : 3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2) :
    gWith (HasOddRadicalFixedCell L w n d R) n ≤ 2^(s^3+2*s+((d^2+s^2)*R+(s^2*R+s^3))) := by
  rw [pow_add]
  apply (gWith_by_restricted_kernel_le (fun W => Group.IsSolvable W)
    (fun W => HasOddRadicalFixedOver L W n d R) w n _ ?_ ?_).trans
    (Nat.mul_le_mul_right _ (gWith_odd_solvable_le_binary_cubic ho hw))
  · rintro W W' D e ⟨T,hT,⟨⟨f,hf⟩,hR⟩,hr,⟨S⟩⟩
    let e' := Subgroup.centerCongr e
    let j := (MulEquiv.refl (MulAut (Multiplicative (Fin d → ZMod 2)))).prodCongr
      ((MulAut.congr e.symm).prodCongr (MulEquiv.refl (MulAut L)))
    exact ⟨T,by simpa only [Nat.card_congr e'.toEquiv] using hT,
      ⟨⟨j.toMonoidHom.comp f,j.injective.comp hf⟩,hR⟩,hr,⟨changeKernel e' S⟩⟩
  · intro W hW _
    exact fixed_le L W hn hs (hW ▸ ho) (hW ▸ hw) ((Subgroup.center W).card_subgroup_dvd_card.trans (hW ▸ hwn)) hL

/-- The odd subgroup order and Frattini dimension vary in the terminal census. -/
def HasOddRadicalFixedTerminal (L : FiniteGrp.{0}) (a q R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ w∈q.divisors, ∃ d≤a, HasOddRadicalFixedCell L w (Nat.card D) d R D

theorem gWith_oddRadicalFixedTerminal_le (L : FiniteGrp.{0}) {a q s R n : ℕ} (hn : 0<n) (hs : oddPart n≤2^s)
    (ho : Odd q) (hqn : q∣n) (hq : q≤2^s)
    (hL : 3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2) :
    gWith (HasOddRadicalFixedTerminal L a q R) n ≤ 2^(a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3)) := by
  classical
  let C (i : q.divisors × Fin (a+1)) := HasOddRadicalFixedCell L i.1.val n i.2.val R
  have hrow (i : q.divisors × Fin (a+1)) : gWith (C i) n ≤ 2^(s^3+2*s+((a^2+s^2)*R+(s^2*R+s^3))) := by
    have h := (Nat.mem_divisors.mp i.1.property).1
    apply (cell_le L hn hs ((Nat.le_of_dvd ho.pos h).trans hq) (ho.of_dvd_nat h) (h.trans hqn) hL).trans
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

/-- info: 'Erdos1160.three_mul_rank_le_two_mul_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.three_mul_rank_le_two_mul_of_odd

/-- info: 'Erdos1160.card_odd_fixed_mulAut_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_odd_fixed_mulAut_prod_le

/-- info: 'Erdos1160.gWith_oddRadicalFixedTerminal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_oddRadicalFixedTerminal_le
