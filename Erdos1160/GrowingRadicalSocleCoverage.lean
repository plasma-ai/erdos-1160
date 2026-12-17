module

public import Erdos1160.GrowingSocleTupleBudget
public import Erdos1160.SimpleSectionsOfExtensions
public import Erdos1160.LowCostSocleRemainder
import Erdos1160.RadicalFreeProductSocleProfile
import all Erdos1160.ChiefFactorLogBound
import Erdos1160.ProductSocleCensusArithmetic
import Erdos1160.NormalSylowTwoNilpotentComplementTail

/-! # Counts from the actual simple-type census of a radical quotient -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Only the actual orders occurring in the radical quotient's socle need pass the census test. -/
def HasRadicalSocleOrdersIn (P : ℕ → Prop) (W : FiniteGrp.{0}) : Prop :=
  let D := FiniteGrp.of (W ⧸ solvableRadical W)
  Nat.card D = 1 ∨ ∃ (j : ℕ) (F : Fin (j+1) → FiniteGrp.{0}),
    HasRadicalFreeSocleType (∀ i, F i) D ∧
      ∀ i, IsSimpleGroup (F i) ∧ ¬ IsMulCommutative (F i) ∧ P (Nat.card (F i))

/-- Each nonabelian simple socle coordinate of the radical quotient is a section of the original group. -/
theorem hasRadicalSocleOrdersIn_of_simple_sections {P : ℕ → Prop} {W : FiniteGrp.{0}}
    (hW : ∀ (S : FiniteGrp.{0}) [IsSimpleGroup S], ¬ Group.IsSolvable S →
      IsGroupSection S W → P (Nat.card S)) :
    HasRadicalSocleOrdersIn P W := by
  classical
  let D := FiniteGrp.of (W ⧸ solvableRadical W)
  obtain ⟨k,s,hzero,_,_,_,F,hF,hD⟩ :=
    exists_nonabelian_simple_socle_profile D (quotient_solvableRadical_no_solvable_normal_subgroup W)
  cases k with
  | zero => exact Or.inl (hzero.mp rfl)
  | succ j =>
    refine Or.inr ⟨j,F,hD,?_⟩
    intro i
    obtain ⟨e⟩ := hD.2
    let : IsSimpleGroup (F i) := (hF i).2.1
    have hns : ¬ Group.IsSolvable (F i) := fun hs =>
      (hF i).2.2 ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hsec : IsGroupSection (F i) D :=
      ⟨socle D,(Pi.evalMonoidHom (fun j => (F j : Type)) i).comp e.toMonoidHom,
        (Function.surjective_eval i).comp e.surjective⟩
    have h := hW (F i) hns (IsGroupSection.of_surjective (QuotientGroup.mk' (solvableRadical W))
      (QuotientGroup.mk'_surjective _) hsec)
    exact ⟨(hF i).2.1,(hF i).2.2,h⟩

theorem hasRadicalSocleOrdersIn_of_bounded_sections {P : ℕ → Prop} {B : ℕ} {W : FiniteGrp.{0}}
    (hW : HasBoundedSimpleSections B W) (hP : ∀ r, 0 < r → r ≤ B → P r) :
    HasRadicalSocleOrdersIn P W :=
  hasRadicalSocleOrdersIn_of_simple_sections fun S _ hn h => hP _ Nat.card_pos (hW S hn h)

/-- A surviving group supplies an actual simple section of an order failing the arithmetic test. -/
theorem exists_large_simple_section_of_not_growingRegularSocle {s : ℕ} {W : FiniteGrp.{0}}
    (hW : ¬ HasRadicalSocleOrdersIn (fun r => 3*(r*r.primeFactorsList.length) ≤ s^2) W) :
    ∃ S : FiniteGrp.{0}, IsSimpleGroup S ∧ ¬ Group.IsSolvable S ∧ IsGroupSection S W ∧
      Nat.card S ∣ Nat.card W ∧ s^2 < 3*(Nat.card S*(Nat.card S).primeFactorsList.length) := by
  by_contra hn
  apply hW
  apply hasRadicalSocleOrdersIn_of_simple_sections
  intro S hsimple hnsol hsec
  by_contra! hlarge
  exact hn ⟨S,hsimple,hnsol,hsec,hsec.card_dvd,hlarge⟩

/-- The census condition concerns the actual factors of the radical quotient. -/
theorem lowCostRadicalQuotient_of_growingSocleCensus {s : ℕ} {P : ℕ → Prop}
    {W : FiniteGrp.{0}} (hsize : Nat.card W ≤ 2^s) (hW : HasRadicalSocleOrdersIn P W)
    (hP : ∀ r, 0 < r → P r →
      gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) r ≤ r^(s^2/3)) :
    HasSolvableRadicalQuotientIn (HasLowCostSocleProfileWith
      (fun r => gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) r) (2*(s^3/3))) W := by
  classical
  let D := FiniteGrp.of (W ⧸ solvableRadical W)
  let d := Nat.card D
  change HasLowCostSocleProfileWith _ _ D
  rcases hW with h | ⟨j,F,hD,hF⟩
  · exact ⟨D,⟨MulEquiv.refl _⟩,Or.inl h⟩
  let : ∀ i, IsSimpleGroup (F i) := fun i => (hF i).1
  let r (i : Fin (j+1)) := Nat.card (F i)
  have hs (i) : 0 < r i := Nat.card_pos
  have hd : (∏ i, r i) ∣ d := by
    obtain ⟨e⟩ := hD.2
    change (∏ i, Nat.card (F i)) ∣ Nat.card D
    rw [← Nat.card_pi,← Nat.card_congr e.toEquiv]
    exact (socle D).card_subgroup_dvd_card
  have hdm : d ≤ 2^s := (Nat.le_of_dvd Nat.card_pos (solvableRadical W).card_quotient_dvd_card).trans hsize
  have hlen : j < d.primeFactorsList.length := by
    rw [primeFactorsList_length_eq_sum_add_quotient_of_prod_dvd Nat.card_pos r hs hd]
    have h : ∑ i : Fin (j+1), (1 : ℕ) ≤ ∑ i, (r i).primeFactorsList.length :=
      Finset.sum_le_sum (fun i _ => (by decide : 1 ≤ 2).trans
        (two_le_primeFactorsList_length_of_nonabelian (F i) (hF i).2.1))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one] at h
    omega
  have hbits := growing_socle_tuple_cost_le
    (fun a => gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) a) r
    (show 0 < d from Nat.card_pos) hdm hs hd
    (fun i => (by decide : 1 ≤ 2).trans (two_le_primeFactorsList_length_of_nonabelian (F i) (hF i).2.1))
    (fun i => hP (r i) (hs i) (hF i).2.2)
  let orders (i : Fin (j+1)) : Fin d := ⟨r i-1,by
    have := Nat.le_of_dvd (show 0 < d from Nat.card_pos) ((Finset.dvd_prod_of_mem r (Finset.mem_univ i)).trans hd)
    have := hs i
    omega⟩
  have he : socleProfileFactorOrder orders = r := by
    funext i
    change r i - 1 + 1 = r i
    have := hs i
    omega
  refine ⟨D,⟨MulEquiv.refl _⟩,Or.inr ⟨⟨j,hlen⟩,orders,?_,?_⟩⟩
  · rw [he]
    exact hbits.trans
      (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos _))
  · rw [he]
    exact ⟨F,fun i => ⟨rfl,inferInstance,(hF i).2.1⟩,hD⟩

end Erdos1160

/-- info: 'Erdos1160.lowCostRadicalQuotient_of_growingSocleCensus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.lowCostRadicalQuotient_of_growingSocleCensus
