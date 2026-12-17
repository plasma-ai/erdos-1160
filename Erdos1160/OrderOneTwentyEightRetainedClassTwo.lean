module

public import Erdos1160.BinaryQuadraticFive
public import Erdos1160.HigmanClassTwoDouble
public import Erdos1160.HigmanSpanningCount

@[expose] public section

set_option autoImplicit false

open Finset CategoryTheory

namespace Erdos1160.Higman

open Classical in
private theorem spanning_image_zero_of_dimension (d k : ℕ) (hk : d * (d + 1) / 2 < k) :
    ((spanning d k).image (hclass d k)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  have hsp : Spans b := by simpa [spanning] using hb
  have hdim := LinearMap.finrank_le_finrank_of_surjective
    ((coefficientLinearMap_surjective_iff b).mpr hsp)
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, card_idx] at hdim
  omega

open Classical in
private theorem spanning_image_five_one_le_seven :
    ((spanning 5 1).image (hclass 5 1)).card ≤ 7 := by
  obtain ⟨b, hb⟩ := exists_seven_rank_five_higman_models
  let S := (spanning 5 1).image (hclass 5 1)
  let T := (univ : Finset (Fin 7)).image (fun i => hclass 5 1 (b i))
  have hsub : S ⊆ T := by
    apply Finset.image_subset_iff.mpr
    intro c hc
    obtain ⟨i, hi⟩ := hb c (by simpa [spanning] using hc)
    exact mem_image.mpr ⟨i, mem_univ _, (cls_eq_iff _ _).mpr hi⟩
  calc
    _ ≤ T.card := card_le_card hsub
    _ ≤ (univ : Finset (Fin 7)).card := card_image_le
    _ = 7 := by simp

open Classical in
private theorem spanning_image_zero_target_le_one (d : ℕ) :
    ((spanning d 0).image (hclass d 0)).card ≤ 1 := by
  have hcard : Fintype.card (Idx d → Fin 0 → ZMod 2) = 1 := by
    simp
  calc
    _ ≤ (spanning d 0).card := card_image_le
    _ ≤ Fintype.card (Idx d → Fin 0 → ZMod 2) := card_le_univ _
    _ = 1 := hcard

open Classical in
/-- At order 64, the three- and four-generator cases are the two
variable contributions to the central-elementary-square count. -/
theorem class_two_order_sixty_four_le_of_class_counts (a b : ℕ)
    (ha : ((spanning 3 3).image (hclass 3 3)).card ≤ a)
    (hb : ((spanning 4 2).image (hclass 4 2)).card ≤ b) :
    gWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 64 ≤ a + b + 8 := by
  have h := central_elementary_square_count_eq_sum 6
  change gWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 64 = _ at h
  rw [h]
  let cap (d : ℕ) : ℕ :=
    if d = 3 then a else if d = 4 then b else if d = 5 then 7 else if d = 6 then 1 else 0
  have hsum : ∑ d ∈ range 7, ((spanning d (6 - d)).image (hclass d (6 - d))).card ≤
      ∑ d ∈ range 7, cap d := by
    apply sum_le_sum
    intro d hd
    have hd' := mem_range.mp hd
    interval_cases d
    · exact (spanning_image_zero_of_dimension 0 6 (by decide)).le
    · exact (spanning_image_zero_of_dimension 1 5 (by decide)).le
    · exact (spanning_image_zero_of_dimension 2 4 (by decide)).le
    · exact ha
    · exact hb
    · exact spanning_image_five_one_le_seven
    · exact spanning_image_zero_target_le_one 6
  have hcap : ∑ d ∈ range 7, cap d = a + b + 8 := by
    simp [sum_range_succ, cap]
  exact hcap ▸ hsum

open Classical in
private theorem spanning_class_lower (d k B : ℕ) (hk : k ≤ d * (d + 1) / 2)
    (h : glCard d * glCard k * (B - 1) <
      ∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) :
    B ≤ #((spanning d k).image (hclass d k)) := by
  have hcard := card_le_mul_card_image (f := hclass d k) (spanning d k)
    (glCard d * glCard k) (fun _ ha => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact card_fiber_le d k b hb)
  rw [card_spanning_eq_prod d k hk] at hcard
  by_contra! hB
  exact (not_lt_of_ge (hcard.trans (Nat.mul_le_mul_left _ (by omega)))) h

open Classical in
/-- The order-128 count adds four coordinate families and the elementary abelian class. -/
theorem class_two_order_one_twenty_eight_ge_of_class_counts (a b c d : ℕ)
    (ha : a ≤ ((spanning 3 4).image (hclass 3 4)).card)
    (hb : b ≤ ((spanning 4 3).image (hclass 4 3)).card)
    (hc : c ≤ ((spanning 5 2).image (hclass 5 2)).card)
    (hd : d ≤ ((spanning 6 1).image (hclass 6 1)).card) :
    a + b + c + d + 1 ≤ gWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 128 := by
  let lower (i : ℕ) : ℕ :=
    if i = 3 then a else if i = 4 then b else if i = 5 then c
    else if i = 6 then d else if i = 7 then 1 else 0
  have hl (i : ℕ) (hi : i ∈ range 8) :
      lower i ≤ #((spanning i (7 - i)).image (hclass i (7 - i))) := by
    have hi' := mem_range.mp hi
    interval_cases i
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact spanning_class_lower 7 0 1 (by decide) (by decide +kernel)
  have hsum := sum_le_sum hl
  have hclasses := central_elementary_square_count_eq_sum 7
  change gWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 128 = _ at hclasses
  rw [← hclasses] at hsum
  have hlower : ∑ i ∈ range 8, lower i = a + b + c + d + 1 := by
    simp [sum_range_succ, lower]
  exact hlower ▸ hsum

open Classical in
/-- Fixed-dimension bounds at orders 64 and 128 certify classes outside the doubled image. -/
theorem order_one_twenty_eight_retained_class_two_ge_of_class_counts (a b c d u v : ℕ)
    (ha : a ≤ ((spanning 3 4).image (hclass 3 4)).card)
    (hb : b ≤ ((spanning 4 3).image (hclass 4 3)).card)
    (hc : c ≤ ((spanning 5 2).image (hclass 5 2)).card)
    (hd : d ≤ ((spanning 6 1).image (hclass 6 1)).card)
    (hu : ((spanning 3 3).image (hclass 3 3)).card ≤ u)
    (hv : ((spanning 4 2).image (hclass 4 2)).card ≤ v) :
    a + b + c + d + 1 - (u + v + 8) ≤
      (classesWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 128 \
        (doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 64}))).ncard := by
  have h := central_square_count_sub_le_classes_outside_double 64
  have hl := class_two_order_one_twenty_eight_ge_of_class_counts a b c d ha hb hc hd
  have hup := class_two_order_sixty_four_le_of_class_counts u v hu hv
  have hbudget : a + b + c + d + 1 - (u + v + 8) ≤
      gWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 128 -
      gWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 64 := by omega
  exact hbudget.trans h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order_one_twenty_eight_retained_class_two_ge_of_class_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order_one_twenty_eight_retained_class_two_ge_of_class_counts
