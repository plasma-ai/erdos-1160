module

public import Erdos1160.Order12600Cover
public import Erdos1160.OrderTwentyFiveActionCount
public import Erdos1160.EvenInvolutionCycleSum
import all Erdos1160.Order1260SimpleDivisors

@[expose] public section

open Equiv Subgroup Finset Erdos1160.WeightedCosets Erdos1160.OrderTwentyFiveActions

namespace Erdos1160.Order12600

theorem even_marked_twenty_eight :
    gWith (fun G => IsSimpleGroup G ∧ Marked 28 2 2 G) 12600 ≤ 142631439171789030059373279560859648 := by
  classical
  let d : ℕ := 28
  let C := cls '' {A : FiniteGrp.{0} | Nat.card A = 25}
  let : Finite C := (classes_finite 25).to_subtype
  let := Fintype.ofFinite C
  have hrep (c : C) : ∃ A : FiniteGrp.{0}, Nat.card A = 25 ∧ cls A = c.val := c.property
  choose A hA hAc using hrep
  let V := Σ c : C, Inventory (A c) d
  let T := (V × EvenInvolutions d) × EvenInvolutions d
  let groupClass (t : T) := cls (FiniteGrp.of ↥((model (A t.1.1.1) t.1.1.2 ⊔ zpowers t.1.2.val) ⊔ zpowers t.2.val))
  have hsub : classesWith (fun G => IsSimpleGroup G ∧ Marked 28 2 2 G) 12600 ⊆ Set.range groupClass := by
    rintro _ ⟨G, ⟨hG,hP⟩,rfl⟩
    let : IsSimpleGroup G := hP.1
    obtain ⟨⟨ρ,hρ⟩,hS⟩ := hP.2
    let S : Sylow 5 G := default
    obtain ⟨hs,t,u,ht,hu,hgen⟩ := hS S
    let S' := FiniteGrp.of S
    let c : C := ⟨cls S', S', hs, rfl⟩
    obtain ⟨m⟩ := (cls_eq_iff (A c) S').mp (hAc c)
    obtain ⟨v,F,hF,hm⟩ := exists_model (A c) S.toSubgroup hs m ρ hρ
    let x : EvenInvolutions d := ⟨F t,by rw [← map_pow,← ht,pow_orderOf_eq_one,map_one],
      sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) F t⟩
    let y : EvenInvolutions d := ⟨F u,by rw [← map_pow,← hu,pow_orderOf_eq_one,map_one],
      sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) F u⟩
    have he : F.range = (model (A c) v ⊔ zpowers x.val) ⊔ zpowers y.val := by
      rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, Subgroup.map_sup, hm,
        MonoidHom.map_zpowers, MonoidHom.map_zpowers]
    exact ⟨⟨⟨⟨c,v⟩,x⟩,y⟩, ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr he)⟩).symm⟩
  have hcard : Nat.card V ≤ 2 * (d/25+1) * (6+d/5).choose 6 := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _c : C, (d/25+1)*(6+d/5).choose 6 := sum_le_sum fun c _ => card_inventory_le (A c) (hA c) d
      _ = Nat.card C * ((d/25+1)*(6+d/5).choose 6) := by simp [Nat.card_eq_fintype_card]
      _ = _ := by
        have hc : Nat.card C = g 25 := by rw [Nat.card_coe_set_eq]; rfl
        rw [hc, show g 25 = 2 from g_prime_sq Nat.prime_five, Nat.mul_assoc]
  have hT : Nat.card T ≤ 142631439171789030059373279560859648 := by
    rw [Nat.card_prod,Nat.card_prod]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hcard card_even28) card_even28).trans_eq (by decide)
  exact (Set.ncard_le_ncard hsub (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hT)

end Erdos1160.Order12600

/-- info: 'Erdos1160.Order12600.even_marked_twenty_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12600.even_marked_twenty_eight
