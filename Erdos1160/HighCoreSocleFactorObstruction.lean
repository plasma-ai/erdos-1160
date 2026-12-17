module

public import Erdos1160.SocleBinaryDefect
public import Erdos1160.StrictHighSocleExcessRemainder

import Erdos1160.NormalPrimeCoreCharacteristic
import Erdos1160.SolvableOddAutomorphism
import Erdos1160.SolvableOddCoreQuotient
import Erdos1160.SolvableRadicalQuotient

/-! # Actual socle factors of groups escaping the high binary core cutoff -/

@[expose] public section

open Finset

namespace Erdos1160

local instance coreSocleDefectPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The radical of the binary-core quotient has a normal odd subgroup whose automorphisms
contain a copy of its binary Sylow subgroup. -/
theorem exists_odd_radical_subgroup_covering_binary {G : Type*} [Group G] [Finite G]
    (T : Sylow 2 G) :
    let R := solvableRadical (G ⧸ T.normalCore)
    ∃ H : Subgroup R, H.Normal ∧ Odd (Nat.card H) ∧
      ordProj[2] (Nat.card R) ≤ ordProj[2] (Nat.card (MulAut H)) ∧
      ordProj[2] (Nat.card R) ≤ Nat.card H ^ 2 := by
  let Q := G ⧸ T.normalCore
  let R := solvableRadical Q
  have hcore (D : Subgroup Q) (hD : D.Normal) (hDp : IsPGroup 2 D) : D = ⊥ :=
    @normal_pgroup_eq_bot_sylowCore_quotient G _ 2 _ T D hD hDp
  have hRcore (D : Subgroup R) (hD : D.Normal) (hDp : IsPGroup 2 D) : D = ⊥ :=
    @no_normal_p_subgroup_of_normal_subgroup Q _ 2 _ R _ hcore D hD hDp
  obtain ⟨H, hH, hodd, hfaith⟩ := exists_normal_odd_subgroup_faithful_binary_conjugation hRcore
  let : H.Normal := hH
  let P : Sylow 2 R := default
  let f := (MulAut.conjNormal (H := H)).comp (P : Subgroup R).subtype
  have hf : Function.Injective f := hfaith P P.isPGroup'
  have hfp : IsPGroup 2 f.range := P.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨A, hA⟩ := hfp.exists_le_sylow
  have hle : ordProj[2] (Nat.card R) ≤ Nat.card A := by
    rw [← P.card_eq_multiplicity, Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
    exact Subgroup.card_le_of_le hA
  exact ⟨H, hH, hodd, hle.trans_eq A.card_eq_multiplicity, hle.trans (card_sylow_two_mulAut_odd_solvable_le hodd A)⟩

/-- A dyadic allowance for the terminal binary part passes through every solvable radical. -/
theorem hasSmallTwoPartCoreQuotient_of_terminal_binary_allowance {G : FiniteGrp.{0}} {n b U : ℕ}
    (hG : Nat.card G = n) (hb : 2 * (oddPart n).log2 + 1 + b ≤ U)
    (hD : ordProj[2] (Nat.card (G ⧸ solvableRadical G)) ≤
      2 ^ b * oddPart (Nat.card (G ⧸ solvableRadical G)) ^ 2) :
    HasSmallTwoPartCoreQuotient U G := by
  let T : Sylow 2 G := default
  let Q := G ⧸ T.normalCore
  let R := solvableRadical Q
  let D := Q ⧸ R
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  have e : D ≃* (G ⧸ solvableRadical G) := quotientSolvableRadicalEquiv T.normalCore
  have hD' : ordProj[2] (Nat.card D) ≤ 2 ^ b * oddPart (Nat.card D) ^ 2 := by
    rw [Nat.card_congr e.toEquiv]
    exact hD
  obtain ⟨H, _, hHodd, _, hR⟩ := exists_odd_radical_subgroup_covering_binary T
  have hHr : Nat.card H ≤ oddPart (Nat.card R) := by
    apply Nat.le_of_dvd (odd_oddPart Nat.card_pos.ne').pos
    apply ((Nat.coprime_two_right.mpr hHodd).pow_right ((Nat.card R).factorization 2)).dvd_of_dvd_mul_left
    rw [two_pow_mul_oddPart]
    exact H.card_subgroup_dvd_card
  have hR' : ordProj[2] (Nat.card R) ≤ oddPart (Nat.card R) ^ 2 :=
    hR.trans (Nat.pow_le_pow_left hHr 2)
  have hQcard : Nat.card Q = Nat.card D * Nat.card R := R.card_eq_card_quotient_mul_card_subgroup
  have hQ : ordProj[2] (Nat.card Q) ≤ 2 ^ b * oddPart (Nat.card Q) ^ 2 := by
    have ho : oddPart (Nat.card D * Nat.card R) = oddPart (Nat.card D) * oddPart (Nat.card R) :=
      Nat.ordCompl_mul _ _ 2
    rw [hQcard, Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne', ho, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul hD' hR'
  have hn : 0 < n := hG ▸ Nat.card_pos
  have hodd := odd_oddPart hn.ne'
  have hcard := hG.trans (two_pow_mul_oddPart n).symm
  obtain ⟨u, _, hu, _⟩ := exists_card_sylow_core_quotient T hcard hodd.not_two_dvd_nat
  have hqo : oddPart (Nat.card Q) = oddPart n := by
    change oddPart (Nat.card (G ⧸ T.normalCore)) = oddPart n
    rw [hu]
    exact Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hodd.not_two_dvd_nat
  rw [hqo] at hQ
  have hs : oddPart n ^ 2 < 2 ^ (2 * ((oddPart n).log2 + 1)) := by
    calc
      _ < (2 ^ ((oddPart n).log2 + 1)) ^ 2 := Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
      _ = _ := by rw [← pow_mul, Nat.mul_comm ((oddPart n).log2 + 1)]
  have hexp : (Nat.card Q).factorization 2 < b + 2 * ((oddPart n).log2 + 1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact hQ.trans_lt (Nat.mul_lt_mul_of_pos_left hs (Nat.two_pow_pos b))
  exact ⟨T, (show (Nat.card Q).factorization 2 ≤ U by omega)⟩

/-- A component of the actual socle of the radical quotient exceeds its share of the
available binary allowance, even after the allowance is divided across every component. -/
def HasExceptionalBinarySocleFactor (W : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ (k : ℕ) (F : Fin k → FiniteGrp.{0}), HasRadicalFreeSocleType (∀ i, F i) D ∧
    (∀ i, IsSimpleGroup (F i) ∧ ¬ IsMulCommutative (F i)) ∧
    ∃ i, 2 ^ (W / k) * oddPart (Nat.card (F i)) ^ 2 <
      2 * ordProj[2] (Nat.card (F i)) * ordProj[2] (Nat.card (OuterAutomorphismGroup (F i)))

/-- Failure of a core cutoff forces an exceptional component in the actual radical quotient. -/
theorem exceptionalBinarySocleFactor_of_core_cutoff_failure {G : FiniteGrp.{0}} {n U : ℕ}
    (hG : Nat.card G = n) (hU : 2 * (oddPart n).log2 + 1 ≤ U)
    (hcore : ¬ HasSmallTwoPartCoreQuotient U G) :
    HasExceptionalBinarySocleFactor (U - (2 * (oddPart n).log2 + 1))
      (FiniteGrp.of (G ⧸ solvableRadical G)) := by
  classical
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  let w := U - (2 * (oddPart n).log2 + 1)
  obtain ⟨k, _, _, _, _, _, F, hF, hD⟩ :=
    exists_nonabelian_simple_socle_profile D (quotient_solvableRadical_no_solvable_normal_subgroup G)
  have hs (i : Fin k) := (hF i).2
  let : ∀ i, IsSimpleGroup (F i) := fun i => (hs i).1
  refine ⟨k, F, hD, hs, ?_⟩
  by_contra! h
  apply hcore
  have hw : k * (w / k) ≤ w := Nat.mul_div_le w k
  apply hasSmallTwoPartCoreQuotient_of_terminal_binary_allowance hG
    (b := k * (w / k)) (by have he : 2 * (oddPart n).log2 + 1 + w = U := Nat.add_sub_of_le hU; omega)
  exact binaryPart_le_of_factorwise_socle_allowance F (fun i => (hs i).2) D hD h

end Erdos1160
