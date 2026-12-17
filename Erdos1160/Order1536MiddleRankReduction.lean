module

public import Erdos1160.NormalSylowTwoClassTwoRankBudget
import all Erdos1160.RankTwoGroup

@[expose] public section

open Finset Subgroup

namespace Erdos1160

open Higman

private theorem order512_high_rank_has_central_elementary_squares (P : FiniteGrp.{0})
    (hcard : Nat.card P = 512) (hrank : 8 ≤ Group.rank P) :
    HasCentralElementarySquares P := by
  let H := frattini P
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hcard
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent P := hp.isNilpotent
  have hmul := H.card_mul_index
  rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hcard] at hmul
  have hH : Nat.card H ≤ 2 := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hrank
    have hle : Nat.card H * 256 ≤ 2 * 256 :=
      (Nat.mul_le_mul_left _ hpow).trans_eq hmul
    exact Nat.le_of_mul_le_mul_right hle (by decide)
  have hc : H ≤ center P := by
    by_cases h : H = ⊥
    · simp [h]
    · have hI := Group.IsNilpotent.inf_center_ne_bot_of_normal h
      have hcardI := (H ⊓ center P).one_lt_card_iff_ne_bot.mpr hI
      have he : H ⊓ center P = H := eq_of_le_of_card_ge inf_le_left (by omega)
      rw [← he]
      exact inf_le_right
  have hs : closure (Set.range fun x : P => x ^ 2) ≤ H := by
    apply (closure_le H).mpr
    rintro _ ⟨x, rfl⟩
    exact exponentTwoLayer_top_le_frattini hp (square_mem_exponentTwoLayer (mem_top x))
  refine ⟨hs.trans hc, fun x => ?_⟩
  apply Subtype.ext
  let y : H := ⟨x.val, hs x.property⟩
  have hpos : 0 < Nat.card H := Nat.card_pos
  have he : Nat.card H = 1 ∨ Nat.card H = 2 := by omega
  have hy : y ^ 2 = 1 := by
    rcases he with he | he
    · have h := pow_card_eq_one' (x := y)
      rw [he, pow_one] at h
      simp [h]
    · exact he ▸ pow_card_eq_one' (x := y)
  exact congrArg (fun z : H => (z : P)) hy

private theorem order512_low_rank_isCyclic (P : FiniteGrp.{0}) (hcard : Nat.card P = 512)
    (hrank : Group.rank P ≤ 1) : IsCyclic P := by
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos := Group.rank_pos (G := P)
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec P
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, by simpa [zpowers_eq_closure] using hgen⟩

private theorem order512_low_rank_count_le :
    gWith (fun P => Group.rank P ≤ 1) 512 ≤ 1 := by
  let C := FiniteGrp.of (Multiplicative (ZMod 512))
  have hc : Nat.card C = 512 := by
    change Nat.card (Multiplicative (ZMod 512)) = 512
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcover : classesWith (fun P => Group.rank P ≤ 1) 512 ⊆ {cls C} := by
    rintro _ ⟨P, ⟨hp, hr⟩, rfl⟩
    let : IsCyclic P := order512_low_rank_isCyclic P hp hr
    let : IsCyclic C := inferInstanceAs (IsCyclic (Multiplicative (ZMod 512)))
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff _ _).2 ⟨mulEquivOfCyclicCardEq (hp.trans hc.symm)⟩)
  change (classesWith (fun P => Group.rank P ≤ 1) 512).ncard ≤ 1
  simpa using Set.ncard_le_ncard hcover (Set.finite_singleton (cls C))

private theorem order1536_low_rank_count_le :
    gWith (HasNormalSylowTwoKernel (fun P => Group.rank P ≤ 1)) 1536 ≤ 1 := by
  have h := normal_sylow_two_kernel_classes_le_of_frattini (fun P => Group.rank P ≤ 1) 9 1
    (fun P _ hP => by
      generalize Group.rank P = d at hP ⊢
      interval_cases d <;> decide +kernel)
  exact h.trans (by simpa using order512_low_rank_count_le)

/-- The remaining normal Sylow two classes have a middle-rank kernel without
central elementary squares. The stated constant covers all other kernel classes. -/
theorem normal_sylow_two_order_1536_le_middle_rank_add :
    gWith HasNormalSylowTwo 1536 ≤ 3058978654181 +
      gWith (HasNormalSylowTwoKernel (fun P =>
        (2 ≤ Group.rank P ∧ Group.rank P ≤ 7) ∧ ¬ HasCentralElementarySquares P)) 1536 := by
  let Low := HasNormalSylowTwoKernel (fun P => Group.rank P ≤ 1)
  let Central := HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P)
  let Middle := HasNormalSylowTwoKernel (fun P =>
    (2 ≤ Group.rank P ∧ Group.rank P ≤ 7) ∧ ¬ HasCentralElementarySquares P)
  let L := classesWith Low 1536
  let C := classesWith Central 1536
  let M := classesWith Middle 1536
  have hcover : classesWith HasNormalSylowTwo 1536 ⊆ (C ∪ L) ∪ M := by
    rintro _ ⟨G, ⟨hG, P, hn⟩, rfl⟩
    let d := Group.rank P
    by_cases hlow : d ≤ 1
    · exact Or.inl (Or.inr ⟨G, ⟨hG, P, hn, hlow⟩, rfl⟩)
    by_cases hcentral : HasCentralElementarySquares P
    · exact Or.inl (Or.inl ⟨G, ⟨hG, P, hn, hcentral⟩, rfl⟩)
    have hcard : Nat.card P = 512 := (sylow_two_order_and_index_of_card_three_mul P (a := 9) hG).1
    have hhigh : d ≤ 7 := by
      by_contra! h
      exact hcentral (order512_high_rank_has_central_elementary_squares (FiniteGrp.of P) hcard h)
    have hmid : 2 ≤ d := by omega
    exact Or.inr ⟨G, ⟨hG, P, hn, ⟨hmid, hhigh⟩, hcentral⟩, rfl⟩
  have hC : C.Finite := classesWith_finite _ _
  have hL : L.Finite := classesWith_finite _ _
  have hM : M.Finite := classesWith_finite _ _
  calc
    _ ≤ ((C ∪ L) ∪ M).ncard := Set.ncard_le_ncard hcover ((hC.union hL).union hM)
    _ ≤ (C ∪ L).ncard + M.ncard := Set.ncard_union_le _ _
    _ ≤ (C.ncard + L.ncard) + M.ncard := Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_right
      (Nat.add_le_add normal_sylow_two_class_two_order_1536_le_rank_budget order1536_low_rank_count_le) _

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order_1536_le_middle_rank_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order_1536_le_middle_rank_add
