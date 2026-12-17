module

public import Erdos1160.Order32256RadicalFree
public import Erdos1160.OddSixtyThreeKleinQuotient
import all Erdos1160.Order2688Count
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.PointwiseSixArithmetic
import Erdos1160.Order10752NonsolvableCount
import Erdos1160.SeedThirteenProperLiftRows7
import Erdos1160.ProperSimpleRows4
import Erdos1160.Order8064SimpleCount
import Erdos1160.Order4032NonsolvableCount
import Erdos1160.Order2016Nonsolvable
import all Erdos1160.OrderOneThousandEight
import all Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import all Erdos1160.OrderTwoHundredFiftyTwo
import all Erdos1160.OrderOneHundredTwentySix
import Erdos1160.Order3584Count
import Erdos1160.Order4608CoreCount
import Erdos1160.SolvableChiefFactor

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen
namespace Erdos1160

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def order32256ChiefCost (d q : ℕ) : ℕ :=
  (if d = 2 then 1 else if d = 3 then 2 ^ q.factorization 2 else
    if d = 4 ∧ q = 8064 then 1152 else q) * d ^ (q.factorization d.minFac + 1).choose 2

private theorem order32256_chief_cost :
    ElementaryChiefFactorQuotientBounds (fun _ => True) order32256ChiefCost := by
  intro p r q hp hr Q hQ _
  let : Fact p.Prime := hp
  by_cases h2 : p ^ r = 2
  · obtain ⟨rfl, rfl⟩ := order2688_prime_power_parameters hp.out Nat.prime_two hr
      (by decide : 0 < 1) (h2.trans (pow_one 2).symm)
    have h := gWith_elementary_two_extension_le_of_irreducible_action Q
    rw [hQ] at h
    simpa only [order32256ChiefCost, pow_one, ite_true, one_mul, Nat.prime_two.minFac_eq] using h
  by_cases h3 : p ^ r = 3
  · obtain ⟨rfl, rfl⟩ := order2688_prime_power_parameters hp.out Nat.prime_three hr
      (by decide : 0 < 1) (h3.trans (pow_one 3).symm)
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := gWith_elementary_three_extension_le_of_irreducible_action Q
    rw [hQ] at h
    simpa only [order32256ChiefCost, pow_one, ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_true,
      Nat.prime_three.minFac_eq] using h
  by_cases h4 : p ^ r = 4 ∧ q = 8064
  · obtain ⟨rfl, rfl⟩ := order2688_prime_power_parameters hp.out Nat.prime_two hr
      (by decide : 0 < 2) (h4.1.trans (by decide : (4 : ℕ) = 2 ^ 2))
    obtain rfl := h4.2
    let K := Multiplicative (ZMod 2 × ZMod 2)
    let e : ElementaryAbelianCoordinates 2 2 ≃* K :=
      (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).toAddEquiv.toMultiplicative
    have hc : order32256ChiefCost (2 ^ 2) 8064 = 1152 * 4 ^ 28 := by decide +kernel
    rw [hc]
    change gWith (HasIrreducibleElementaryExtension 2 2 Q) 32256 ≤ 1152 * 4 ^ 28
    have hb := gWith_fixed_klein_quotient_odd_sixty_three_le (a := 7) Q hQ
    rw [hQ] at hb
    refine (Higman.gWith_le_of_order_cover (Q := fun E => Nonempty (GroupExtension K E Q)) ?_).trans hb
    rintro E _ ⟨S, _⟩
    exact ⟨changeKernel e.symm S⟩
  have h := gWith_elementary_abelian_extension_le_of_irreducible_action p r Q
  rw [hQ] at h
  simpa only [order32256ChiefCost, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    hp.out.pow_minFac hr.ne', pow_mul] using h


private def quotientCap32256 : ℕ → ℕ
  | 2 => 74011418314382900625639178402570551
  | 3 => 20274518966691602555010401414676480
  | 4 => 59118288168373621407708559
  | 7 => 35098644776886993734860800
  | 8 => 2229598103801993856
  | 9 => 4230944608648953856
  | 16 => 2514758205440
  | 32 => 451524544
  | 64 => 873880
  | 128 => 1800
  | 256 => 34
  | 512 => 18
  | _ => 0

private theorem quotient_cap {k : ℕ} (hk : k ∈ radicalChiefDivisors 32256) :
    gWith (fun G => ¬ Group.IsSolvable G) (32256 / k) ≤ quotientCap32256 k := by
  have ha (q : ℕ) : gWith (fun G => ¬ Group.IsSolvable G) q ≤ g q :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite q)
  have h : radicalChiefDivisors 32256 = {2,3,4,7,8,9,16,32,64,128,256,512} := by decide +kernel
  rw [h] at hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gWith_order16128_nonsolvable_le
  · exact gWith_order10752_nonsolvable_le
  · exact proper_lifts_8064.trans (Nat.add_le_add_right (radical_free_order8064_le_simple_add.trans
      (Nat.add_le_add_right gWith_order8064_simple_le _)) _)
  · exact (ha _).trans order4608_count_le
  · exact gWith_order4032_nonsolvable_le
  · exact (ha _).trans order3584_count_le
  · exact gWith_order2016_nonsolvable_le
  · exact (ha _).trans g_one_thousand_eight_le
  · exact (ha _).trans g_five_hundred_four_le_873880
  · exact (ha _).trans g_two_hundred_fifty_two_le
  · exact (ha _).trans g_one_hundred_twenty_six_le
  · exact (ha _).trans g_sixty_three_le_eighteen

theorem gWith_order32256_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 32256 ≤ 10062658461491608787733860221751039220945099581 := by
  let P (G : FiniteGrp.{0}) := ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥
  let A (G : FiniteGrp.{0}) := ¬ Group.IsSolvable G
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![fun G => solvableRadical G = ⊥,P]
  have h := Higman.gWith_le_sum_of_order_cover (P := A) (n := 32256) F (by
    intro G _ hns
    by_cases hb : solvableRadical G = ⊥
    · exact ⟨0,hb⟩
    · exact ⟨1,hns,hb⟩)
  simp only [F,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  have hc := gWith_le_sum_elementary_chief_factors_of_fixed_bounds P A order32256ChiefCost
    (fun p r q hp hr Q hQ _ => order32256_chief_cost p r q hr Q hQ trivial) 32256 (by decide) (by
      rintro E _ ⟨hns,hR⟩
      obtain ⟨N,p,r,hN,hNR,_,hmin,hp,hr,hn,he⟩ := exists_minimal_normal_elementary_abelian (solvableRadical E) hR
      let : N.Normal := hN
      let : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
        (f := Subgroup.inclusion hNR) (Subgroup.inclusion_injective hNR)
      exact ⟨N,p,r,hN,hp,hr,hn,he,hmin,fun hh => hns (@Group.isSolvable_of_subgroup_quotient _ _ N hN _ hh)⟩)
  rw [← radicalChiefDivisors_eq] at hc
  have hcost : gWith P 32256 ≤ ∑ k ∈ radicalChiefDivisors 32256,
      quotientCap32256 k * order32256ChiefCost k (32256 / k) :=
    hc.trans (sum_le_sum fun k hk => Nat.mul_le_mul_right _ (quotient_cap hk))
  exact (h.trans (Nat.add_le_add order32256_radical_free_le hcost)).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_order32256_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order32256_nonsolvable_le
