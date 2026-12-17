module

public import Erdos1160.Order2940SimpleDivisors
public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.RadicalFreeProductSocleProfile
import Erdos1160.CoprimeSylowAutomorphismProduct
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The nonsolvable class count at order 2940
-/

@[expose] public section

open Subgroup Finset

namespace Erdos1160

/-- A nontrivial radical-free divisor has a single simple socle factor.
The seven-part of its automorphism group is trivial. -/
private theorem order2940_radical_free_card (G : FiniteGrp.{0}) (hd : Nat.card G ∣ 2940)
    (hG : 1 < Nat.card G)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) :
    Nat.card G = 60 := by
  classical
  obtain ⟨k, s, hzero, _, _, hprod, F, hF, _, ⟨e⟩⟩ :=
    exists_nonabelian_simple_socle_profile G hrad
  have h60 (i : Fin k) : s i = 60 := by
    obtain ⟨hsize, hs, hnc⟩ := hF i
    let : IsSimpleGroup (F i) := hs
    have hns : ¬ Group.IsSolvable (F i) := fun h => hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    exact hsize.symm.trans (card_eq_sixty_of_simple_dvd_2940 hns
      (by rw [hsize]; exact (dvd_prod_of_mem s (mem_univ i)).trans (hprod.trans hd)))
  have hP : (∏ i, s i) = 60 ^ k := by simp [h60]
  have hmax := Nat.le_of_dvd (by decide : 0 < 2940) (hprod.trans hd)
  rw [hP] at hmax
  have hk : k = 1 := by
    have hpos : k ≠ 0 := fun h => (by omega : Nat.card G ≠ 1) (hzero.mp h)
    by_contra! h
    have hlt := Nat.pow_le_pow_right (by decide : 0 < 60) (show 2 ≤ k by omega)
    omega
  have hS : Nat.card (socle G) = 60 := calc
    _ = Nat.card (∀ i, F i) := Nat.card_congr e.toEquiv
    _ = ∏ i, s i := by rw [Nat.card_pi]; exact prod_congr rfl fun i _ => (hF i).1
    _ = 60 := by rw [hP, hk, pow_one]
  have hdiv : 60 ∣ Nat.card G := hS ▸ (socle G).card_subgroup_dvd_card
  have h7 : ¬ 7 ∣ Nat.card G := by
    intro h
    let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    let : Finite (MulAut (socle G)) := Finite.of_injective (fun a : MulAut (socle G) => (a : socle G → socle G))
      DFunLike.coe_injective
    let P : Sylow 7 (MulAut (socle G)) := default
    have hcap : Nat.card P ≤ 1 := by
      apply (card_sylow_mulAut_le_prod_linear_of_not_dvd_card (by rw [hS]; decide) P).trans
      rw [hS]
      decide +kernel
    have hA : 7 ∣ Nat.card (MulAut (socle G)) := h.trans
      (card_dvd_of_injective _ (socle_conjugation_injective_of_radical_free hrad))
    exact (by decide : ¬ 7 ≤ 1) ((Nat.le_of_dvd Nat.card_pos (P.dvd_card_of_dvd_card hA)).trans hcap)
  have classify : ∀ n ∈ (2940 : ℕ).divisors, 60 ∣ n → ¬ 7 ∣ n → n = 60 := by decide +kernel
  exact classify _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hdiv h7

/-- Every nonsolvable group of order 2940 has radical quotient of order sixty. -/
theorem order2940_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2940)
    (hNS : ¬ Group.IsSolvable G) : HasSolvableRadicalQuotientOrder 60 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hn : ¬ Group.IsSolvable Q := by
    intro h
    let : Group.IsSolvable (G ⧸ R) := h
    exact hNS (Group.isSolvable_of_subgroup_quotient R)
  have hcard : 1 < Nat.card Q := by
    by_contra! h
    let : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp h
    exact hn inferInstance
  exact order2940_radical_free_card Q (hG ▸ R.card_quotient_dvd_card) hcard
    (quotient_solvableRadical_no_solvable_normal_subgroup G)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order2940_lift_value : refinedRadicalChiefLiftMultiplier 60 6 2940 = 176460 := by
  decide +kernel

/-- There are at most 176,460 nonsolvable isomorphism classes of order 2940. -/
theorem gWith_order2940_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 2940 ≤ 176460 := by
  have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
    60 6 2940 (refined_radical_chief_factor_bounds _) (by decide) (by decide)
  rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount 60 6 2940 = 176460
    from order2940_lift_value, gWith_radical_quotient_order_self] at h
  exact (Higman.gWith_le_of_order_cover order2940_radical_quotient_cover).trans (h.trans
    ((Nat.mul_le_mul_right _ gWith_order_sixty_radical_free_le_one).trans_eq (one_mul _)))

end Erdos1160

/-- info: 'Erdos1160.order2940_radical_quotient_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2940_radical_quotient_cover

/-- info: 'Erdos1160.gWith_order2940_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2940_nonsolvable_le
