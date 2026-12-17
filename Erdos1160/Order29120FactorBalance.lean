module

public import Erdos1160.PrimePairLocalNormalizers
public import Erdos1160.MovingSocleComponentCoverage

@[expose] public section

namespace Erdos1160

local instance order29120Seven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance order29120Thirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Local normalizers and generating pairs certify square balance at the order of the Suzuki group Sz(8). -/
theorem factor_binary_charge_le_square_order29120 {S : FiniteGrp.{0}} [IsSimpleGroup S]
    (hS : Nat.card S = 29120) (hn : ¬ IsMulCommutative S) :
    2*ordProj[2] (Nat.card S)*ordProj[2] (Nat.card (OuterAutomorphismGroup S)) ≤ oddPart (Nat.card S)^2 := by
  let P : Sylow 7 S := default
  let Q : Sylow 13 S := default
  have h7 (U : Sylow 7 S) := sylow_card_index_of_card_eq_prime_pow_mul U (a := 1) (k := 4160) hS (by decide)
  have h13 (U : Sylow 13 S) := sylow_card_index_of_card_eq_prime_pow_mul U (a := 1) (k := 2240) hS (by decide)
  have hns : ¬ Group.IsSolvable S := fun h => hn (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h))
  obtain ⟨hd,hpos,hmod,_⟩ := cross_sylow_count P (hS ▸ (by decide : 7 ∣ 29120)) hns (h7 P).2
  obtain ⟨he,hrpos,hrmod,_⟩ := cross_sylow_count Q (hS ▸ (by decide : 13 ∣ 29120)) hns (h13 Q).2
  have hlist7 : ∀ r ∈ (4160 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 7] →
      r = 8 ∨ r = 64 ∨ r ∈ ({260,2080} : Finset ℕ) := by decide +kernel
  have hlist13 : ∀ r ∈ (2240 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 13] →
      r = 14 ∨ r = 40 ∨ r = 560 := by decide +kernel
  have hcheap (h : HasRepeatedSylowBinaryBudget 0 S) :
      2*ordProj[2] (Nat.card S)*ordProj[2] (Nat.card (OuterAutomorphismGroup S)) ≤ oddPart (Nat.card S)^2 := by
    simpa only [pow_zero,one_mul] using factor_binary_charge_le_of_repeated_sylow hn h
  rcases hlist7 _ hd hpos hmod with h8 | h64 | hr7
  · exact hcheap ⟨7,1,by decide,by decide,by decide,P,(h7 P).1,h8,by rw [hS,oddPart]; decide +kernel⟩
  · exact hcheap ⟨7,9,by decide,by decide,by decide,P,(h7 P).1,h64,by rw [hS,oddPart]; decide +kernel⟩
  rcases hlist13 _ he hrpos hrmod with h14 | h40 | hr13
  · exact hcheap ⟨13,1,by decide,by decide,by decide,Q,(h13 Q).1,h14,by rw [hS,oddPart]; decide +kernel⟩
  · exact hcheap ⟨13,3,by decide,by decide,by decide,Q,(h13 Q).1,h40,by rw [hS,oddPart]; decide +kernel⟩
  have ht : ∀ r ∈ ({260,2080} : Finset ℕ), ∀ d ∈ (29120 : ℕ).divisors, d < 29120 →
      (29120/d ≤ 4 → 29120 ∣ (29120/d).factorial) →
      ∀ v ∈ (29120/r).divisors, 7 ∣ v → v ∣ d → d/v ≡ 1 [MOD 7] →
      ∀ w ∈ (52 : ℕ).divisors, 13 ∣ w → w ∣ d → d/w ≡ 1 [MOD 13] → False := by decide +kernel
  have hgen := prime_pair_generates_of_local_normalizers hS (fun U => (h7 U).1) (fun U => (h13 U).1)
    (by rw [hr13]; exact ht _ hr7)
  have hdiv := card_mulAut_dvd_generating_prime_pairs (fun U => (h7 U).1) (fun U => (h13 U).1) hgen
  rw [hr13] at hdiv
  have hbound := Nat.ordProj_dvd_ordProj_of_dvd (by have := Nat.card_pos (α := Sylow 7 S); positivity) hdiv 2
  have hnum : ∀ r ∈ ({260,2080} : Finset ℕ), 2*ordProj[2] ((r*(7-1))*(560*(13-1))) ≤ oddPart 29120^2 := by
    rw [oddPart]
    decide +kernel
  apply factor_binary_charge_le_of_aut hn
  rw [hS]
  exact (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (Nat.ordProj_pos _ _) hbound)).trans (hnum _ hr7)

end Erdos1160

/-- info: 'Erdos1160.factor_binary_charge_le_square_order29120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.factor_binary_charge_le_square_order29120
