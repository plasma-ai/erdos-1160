module

public import Erdos1160.Order12600Cover
public import Erdos1160.Order12600MarkedModel
public import Erdos1160.EvenInvolutionCycleSum
import Erdos1160.WeightedCosetWordBounds
import all Erdos1160.Order2520MoverGeneration
import all Erdos1160.Order1260SimpleDivisors

@[expose] public section

open Subgroup Equiv MulAction Finset Erdos1160.WeightedCosets

namespace Erdos1160.Order12600

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def wordCosts : ℕ → ℕ
  | 0 => 1
  | 5 => 6
  | 6 => 6
  | 10 => 46
  | 11 => 72
  | 12 => 42
  | 15 => 341
  | 16 => 768
  | 17 => 720
  | 18 => 288
  | 20 => 2546
  | 21 => 7404
  | 22 => 9624
  | 23 => 6480
  | 24 => 1980
  | 25 => 18981
  | 26 => 67800
  | 27 => 111624
  | 28 => 104112
  | 29 => 55080
  | 30 => 155170
  | 31 => 599316
  | 32 => 1192080
  | 33 => 1405080
  | 34 => 1032696
  | 35 => 1506686
  | 36 => 5261982
  | 37 => 12034032
  | 38 => 17066160
  | 39 => 15857100
  | 40 => 17535700
  | 41 => 47354040
  | _ => 0

theorem gWith_marked_three_hundred_le : gWith ThreeHundred 12600 ≤ 82009169497956528084125494061015040 := by
  classical
  let : Finite (Word Mark 41) := finite_word Mark 41
  let J (w : Word Mark 41) := actionRange A (Option (Space row (decode 41 w))) 42
  let T := Word Mark 41 × EvenInvolutions 42
  let model (v : T) := cls (FiniteGrp.of ↥(J v.1 ⊔ zpowers v.2.val))
  have hsub : classesWith ThreeHundred 12600 ⊆ Set.range model := by
    rintro _ ⟨G,⟨hG,hi,H,hH,h42,⟨e⟩⟩,rfl⟩
    let : IsSimpleGroup G := hi
    obtain ⟨w,F,hF,hJ⟩ := marked_model H hH e.symm h42
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
    obtain ⟨u,hu,hout⟩ := Order2520.exists_involution_outside H hH.1 v hv
    have hgen : H ⊔ zpowers u = ⊤ := hH.2 _ (lt_of_le_of_ne le_sup_left fun he => hout (by
      rw [he]; exact (show zpowers u ≤ H ⊔ zpowers u from le_sup_right) (mem_zpowers u)))
    let t : EvenInvolutions 42 := ⟨F u,by rw [← map_pow,← hu,pow_orderOf_eq_one,map_one],
      sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) F u⟩
    have hr : F.range = J w ⊔ zpowers t.val := by
      rw [← Subgroup.map_top,← hgen,Subgroup.map_sup,hJ,MonoidHom.map_zpowers]
    exact ⟨(w,t),((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr hr)⟩).symm⟩
  have hw : Nat.card (Word Mark 41) ≤ 47354040 :=
    (card_word_le Mark width (fun j => (card_mark j).le) 41).trans
      (cost_le_table width wordCosts 41 (by decide) (by decide +kernel))
  exact (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ((Nat.card_le_card_of_surjective _
    Set.rangeFactorization_surjective).trans ((Nat.card_prod _ _).le.trans
      ((Nat.mul_le_mul hw card_even42).trans_eq (by decide))))

end Erdos1160.Order12600

/-- info: 'Erdos1160.Order12600.gWith_marked_three_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12600.gWith_marked_three_hundred_le
