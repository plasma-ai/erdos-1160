module

public import Erdos1160.CentralSquareCompositionCount
public import Erdos1160.NormalSylowTwoClassTwoRankBudget
import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo

/-!
# Normal Sylow two-subgroups with larger central square images
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private def HasLargeCentralSquareImage (P : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (⊤ : Subgroup P) ≤ center P ∧
    4 ≤ Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup P)))

private def centralSquareRankBound (d t : ℕ) : ℕ :=
  ∑ i : Fin (t - 1), 2 ^ (t - 1) * 2 ^ ((d + d.choose 2) * (t - (i.val + 2)))

private theorem centralSquareRankBound_valid (d t : ℕ) :
    gWith (fun P => HasLargeCentralSquareImage P ∧ Group.rank P = d) (2 ^ (d + t)) ≤
      centralSquareRankBound d t := by
  let Q (i : Fin (t - 1)) (P : FiniteGrp.{0}) :=
    Group.rank P = d ∧ HasCentralSquaresOfThirdLayerOrder (i.val + 2) P
  let X := classesWith (fun P => HasLargeCentralSquareImage P ∧ Group.rank P = d) (2 ^ (d + t))
  let Y (i : Fin (t - 1)) := classesWith (Q i) (2 ^ (d + t))
  have hcover (x : X) : ∃ i, x.val ∈ Y i := by
    obtain ⟨P, ⟨hP, h⟩, hx⟩ := x.property
    let K := exponentTwoLayer (⊤ : Subgroup P)
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp := IsPGroup.of_card hP
    have hi : K.index = 2 ^ d :=
      (index_exponentTwoLayer_top_of_isPGroup hp).trans (congrArg (2 ^ ·) h.2)
    have hk : Nat.card K = 2 ^ t := by
      have hc := K.card_mul_index
      rw [hi, hP, pow_add, mul_comm (2 ^ d)] at hc
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) hc
    obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp (hp.to_subgroup (exponentTwoLayer K))
    have hst := (centralSubgroup_squareKernel_card h.1.1 hk hs).1
    have htwo : 2 ≤ s :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hs ▸ h.1.2)
    let i : Fin (t - 1) := ⟨s - 2, by omega⟩
    have hval : i.val + 2 = s := Nat.sub_add_cancel htwo
    exact ⟨i, P, ⟨hP, h.2, h.1.1, by simpa only [hval] using hs⟩, hx⟩
  let code (x : X) : Σ i : Fin (t - 1), Y i := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hi : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun p : Σ i : Fin (t - 1), Y i => p.2.val) h)
  let : ∀ i, Finite (Y i) := fun _ => classesWith_finite _ _
  refine (Nat.card_le_card_of_injective code hi).trans (Nat.card_sigma.trans_le
    (Finset.sum_le_sum fun i _ => ?_))
  exact rank_centralSquares_normalized_classes_le d t (i.val + 2)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
/-- The order-1536 normal Sylow two branch with central first layer and square image of
size at least four has at most 130373828014 classes. -/
theorem normal_sylow_two_large_central_square_order_1536_le :
    gWith (HasNormalSylowTwoKernel (fun P =>
      exponentTwoLayer (⊤ : Subgroup P) ≤ center P ∧
        4 ≤ Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup P))))) 1536 ≤
      130373828014 := by
  change gWith (HasNormalSylowTwoKernel HasLargeCentralSquareImage) (3 * 2 ^ 9) ≤ _
  refine (normal_sylow_two_kernel_le_rank_sum HasLargeCentralSquareImage 9
    (fun d => centralSquareRankBound d (9 - d)) (by
      intro d hd
      simpa only [Nat.add_sub_of_le hd] using centralSquareRankBound_valid d (9 - d))).trans ?_
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
/-- The order-1536 normal Sylow two branch with central first layer and
square image of order two. -/
theorem normal_sylow_two_central_square_image_two_order_1536_le :
    gWith (HasNormalSylowTwoKernel (HasCentralSquaresOfThirdLayerOrder 1)) 1536 ≤
      1499883939073 := by
  change gWith (HasNormalSylowTwoKernel (HasCentralSquaresOfThirdLayerOrder 1))
    (3 * 2 ^ 9) ≤ _
  let B (d : ℕ) :=
    if d ≤ 7 then (d + 1) * 2 ^ (d + (d + 1).choose 2 * (9 - d - 2)) else 0
  refine (normal_sylow_two_kernel_le_rank_sum _ 9 B (fun d hd => ?_)).trans ?_
  · by_cases hd7 : d ≤ 7
    · have h := rank_centralSquares_thirdLayerTwo_classes_le d (9 - d)
      rw [Nat.add_sub_of_le hd] at h
      simpa only [B, ite_eq_left hd7, and_comm] using h
    · have hcardzero : classesWith (fun P =>
          HasCentralSquaresOfThirdLayerOrder 1 P ∧ Group.rank P = d) (2 ^ 9) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨P, ⟨hP, hthird, hr⟩, _⟩
        let K := exponentTwoLayer (⊤ : Subgroup P)
        have hi : K.index = 2 ^ d :=
          (index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hP)).trans
            (congrArg (2 ^ ·) hr)
        have hk : Nat.card K = 2 ^ (9 - d) := by
          have hc := K.card_mul_index
          rw [hi, hP, ← Nat.add_sub_of_le hd, pow_add, mul_comm (2 ^ d)] at hc
          exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) hc
        have ht := (centralSubgroup_mulEquiv_zmodFour_prod_binary hthird.1 hk hthird.2).1
        omega
      change (classesWith _ _).ncard ≤ B d
      rw [hcardzero, Set.ncard_empty]
      exact Nat.zero_le _
  · dsimp [B]
    decide +kernel

private theorem hasCentralElementarySquares_of_central_layer_card_one (P : FiniteGrp.{0})
    (h : exponentTwoLayer (⊤ : Subgroup P) ≤ center P)
    (hc : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup P))) = 1) :
    Higman.HasCentralElementarySquares P := by
  let R := exponentTwoLayer (⊤ : Subgroup P)
  let T := closure (Set.range fun g : P => g ^ 2)
  have hT : T ≤ R := by
    change closure (Set.range fun g : P => g ^ 2) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    exact square_mem_exponentTwoLayer (mem_top g)
  have hbot : exponentTwoLayer R = ⊥ := Subgroup.eq_bot_of_card_eq _ hc
  refine ⟨hT.trans h, fun x => ?_⟩
  have hs : (x : P) ^ 2 ∈ exponentTwoLayer R := square_mem_exponentTwoLayer (hT x.property)
  rw [hbot, Subgroup.mem_bot] at hs
  exact Subtype.ext hs

/-- All order-1536 groups with a normal Sylow two-subgroup having central first layer. -/
theorem normal_sylow_two_central_firstLayer_order_1536_le :
    gWith (HasNormalSylowTwoKernel (fun P =>
      exponentTwoLayer (⊤ : Subgroup P) ≤ center P)) 1536 ≤ 4689236421267 := by
  let A (P : FiniteGrp.{0}) := Higman.HasCentralElementarySquares P
  let B := HasCentralSquaresOfThirdLayerOrder 1
  let C := HasLargeCentralSquareImage
  let S (K : FiniteGrp.{0} → Prop) := classesWith (HasNormalSylowTwoKernel K) 1536
  have hcover : classesWith (HasNormalSylowTwoKernel (fun P =>
      exponentTwoLayer (⊤ : Subgroup P) ≤ center P)) 1536 ⊆ (S A ∪ S B) ∪ S C := by
    rintro _ ⟨G, ⟨hG, P, hPn, hP⟩, rfl⟩
    let K := exponentTwoLayer (⊤ : Subgroup P)
    have hcard : Nat.card P = 2 ^ 9 := (sylow_two_order_and_index_of_card_three_mul P hG).1
    have hdvd : Nat.card (exponentTwoLayer K) ∣ 2 ^ 9 :=
      hcard ▸ card_subgroup_dvd_card (exponentTwoLayer K)
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases s with _ | s
    · exact Or.inl (Or.inl ⟨G, ⟨hG, P, hPn,
        hasCentralElementarySquares_of_central_layer_card_one (FiniteGrp.of P) hP hs⟩, rfl⟩)
    rcases s with _ | s
    · exact Or.inl (Or.inr ⟨G, ⟨hG, P, hPn, hP, hs⟩, rfl⟩)
    · have hfour : 4 ≤ Nat.card (exponentTwoLayer K) := hs ▸
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ s + 2 by omega)
      exact Or.inr ⟨G, ⟨hG, P, hPn, hP, hfour⟩, rfl⟩
  have hfinite := ((classesWith_finite (HasNormalSylowTwoKernel A) 1536).union
    (classesWith_finite (HasNormalSylowTwoKernel B) 1536)).union
    (classesWith_finite (HasNormalSylowTwoKernel C) 1536)
  calc
    _ ≤ ((S A ∪ S B) ∪ S C).ncard := Set.ncard_le_ncard hcover hfinite
    _ ≤ (S A).ncard + (S B).ncard + (S C).ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 3058978654180 + 1499883939073 + 130373828014 :=
      Nat.add_le_add
        (Nat.add_le_add normal_sylow_two_class_two_order_1536_le_rank_budget
          normal_sylow_two_central_square_image_two_order_1536_le)
        normal_sylow_two_large_central_square_order_1536_le
    _ = _ := rfl

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_large_central_square_order_1536_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_large_central_square_order_1536_le

/-- info: 'Erdos1160.normal_sylow_two_central_firstLayer_order_1536_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_central_firstLayer_order_1536_le
