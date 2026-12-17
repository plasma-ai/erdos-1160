module

public import Erdos1160.OrderThirtyTwoRankData

import Mathlib.Tactic.FinCases

/-!
# Ranked quotient cover

The unmarked roots cover every order-thirty-two quotient of rank at most
three. At rank four the roots over the elementary quotient suffice.
-/

@[expose] public section

namespace Erdos1160

private def wordCheck (j : Fin 95) : Prop :=
  ∀ a : Fin 32, orderThirtyTwoRankEquiv j
    ((((orderThirtyTwoRankChart j).words a).map (orderThirtyTwoRankGenerators j)).prod) = a

private def binaryCheck (j : Fin 95) : Prop :=
  let r := orderThirtyTwoRankChart j
  r.binaryCode 0 = 0 ∧
    (∀ i : Fin r.rank, r.binaryCode (r.generators i) = 2 ^ i.val) ∧
    ∀ a : Fin 32, ∀ i : Fin r.rank,
      r.binaryCode (orderThirtyTwoTableMul r.parent r.assignment a (r.generators i)) =
        r.binaryCode a ^^^ (2 ^ i.val)

private instance (j : Fin 95) : Decidable (wordCheck j) := by
  unfold wordCheck
  infer_instance

private instance (j : Fin 95) : Decidable (binaryCheck j) := by
  unfold binaryCheck
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem orderThirtyTwo_word_check (j : Fin 95) : wordCheck j := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem orderThirtyTwo_binary_check (j : Fin 95) : binaryCheck j := by
  fin_cases j <;> decide +kernel

/-- The listed word multiplies to the given group element. -/
theorem orderThirtyTwoRankWords_prod (j : Fin 95) (a : OrderThirtyTwoRankModel j) :
    (((orderThirtyTwoRankWords j a).map (orderThirtyTwoRankGenerators j)).prod) = a :=
  (orderThirtyTwoRankEquiv j).injective (orderThirtyTwo_word_check j (orderThirtyTwoRankEquiv j a))

/-- The rank label of a quotient chart is its generator rank. -/
theorem orderThirtyTwoRankModel_rank (j : Fin 95) :
    Group.rank (OrderThirtyTwoRankModel j) = (orderThirtyTwoRankChart j).rank := by
  let r := orderThirtyTwoRankChart j
  let e := orderThirtyTwoRankEquiv j
  let g := orderThirtyTwoRankGenerators j
  have hc := orderThirtyTwo_binary_check j
  change r.binaryCode 0 = 0 ∧
    (∀ i : Fin r.rank, r.binaryCode (r.generators i) = 2 ^ i.val) ∧
    ∀ a : Fin 32, ∀ i : Fin r.rank,
      r.binaryCode (orderThirtyTwoTableMul r.parent r.assignment a (r.generators i)) =
        r.binaryCode a ^^^ (2 ^ i.val) at hc
  have hg (i : Fin r.rank) : e (g i) = r.generators i := e.apply_symm_apply _
  let f0 (x : OrderThirtyTwoRankModel j) : Multiplicative (Fin r.rank → ZMod 2) :=
    Multiplicative.ofAdd (fun i => BinaryPivot.bit (r.binaryCode (e x)) i)
  have h₁ : f0 1 = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    change BinaryPivot.bit (r.binaryCode 0) i = 0
    rw [hc.1]
    simp [BinaryPivot.bit]
  have hstep (a : OrderThirtyTwoRankModel j) (i : Fin r.rank) :
      f0 (a * g i) = f0 a * f0 (g i) := by
    apply Multiplicative.toAdd.injective
    funext k
    have hm : e (a * g i) = orderThirtyTwoTableMul r.parent r.assignment (e a) (r.generators i) := by
      unfold orderThirtyTwoTableMul
      change e (a * g i) = e (e.symm (e a) * e.symm (r.generators i))
      rw [e.symm_apply_apply]
      rfl
    change BinaryPivot.bit (r.binaryCode (e (a * g i))) k =
      BinaryPivot.bit (r.binaryCode (e a)) k + BinaryPivot.bit (r.binaryCode (e (g i))) k
    rw [hm, hg, hc.2.1 i, hc.2.2, BinaryPivot.bit_xor]
  let f : OrderThirtyTwoRankModel j →* Multiplicative (Fin r.rank → ZMod 2) :=
    { toFun := f0
      map_one' := h₁
      map_mul' := map_mul_of_generator_words g (orderThirtyTwoRankWords j)
        (orderThirtyTwoRankWords_prod j) f0 h₁ hstep }
  have hf (i : Fin r.rank) : f (g i) = Multiplicative.ofAdd (Pi.single i 1) := by
    apply Multiplicative.toAdd.injective
    funext k
    change BinaryPivot.bit (r.binaryCode (e (g i))) k = (Pi.single i 1 : Fin r.rank → ZMod 2) k
    rw [hg, hc.2.1 i]
    by_cases h : i = k
    · subst k
      simp [BinaryPivot.bit, Nat.testBit_two_pow_self]
    · have h' : i.val ≠ k.val := fun hh => h (Fin.ext hh)
      simp [BinaryPivot.bit, Nat.testBit_two_pow_of_ne h', Ne.symm h]
  exact le_antisymm (group_rank_le_of_generator_words r.rank g (orderThirtyTwoRankWords j)
      (orderThirtyTwoRankWords_prod j)) (group_rank_ge_of_binary_images r.rank f g hf)

private def matchesRoot (q : Order32UnmarkedRootIndex) (j : Fin 95) : Prop :=
  let r := orderThirtyTwoRankChart j
  r.parent = q.val.1 ∧
    r.assignment = order32StateAssignment (order32OrbitRepresentative q.val.1 q.val.2)

private instance (q : Order32UnmarkedRootIndex) (j : Fin 95) : Decidable (matchesRoot q j) := by
  unfold matchesRoot
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem orderThirtyTwo_match_root : ∀ q : Order32UnmarkedRootIndex, ∃ j : Fin 95, matchesRoot q j := by
  decide +kernel

/-- Groups of order thirty-two and rank at most four occur among the rank-three
or lower charts and the rank-four charts over the elementary quotient. -/
theorem order_thirty_two_low_rank_chart_cover (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 32) (hr : Group.rank G ≤ 4) :
    ∃ j : Fin 95, (orderThirtyTwoRankChart j).rank = Group.rank G ∧
      ((orderThirtyTwoRankChart j).rank ≤ 3 ∨
        (orderThirtyTwoRankChart j).rank = 4 ∧ (orderThirtyTwoRankChart j).parent = 7) ∧
      Nonempty (G ≃* OrderThirtyTwoRankModel j) := by
  have h (p : Order32UnmarkedRootIndex)
      (e : G ≃* OrderThirtyTwoStateModel (order32OrbitRepresentative p.val.1 p.val.2)) :
      ∃ j : Fin 95, (orderThirtyTwoRankChart j).rank = Group.rank G ∧
        (orderThirtyTwoRankChart j).parent = p.val.1 ∧ Nonempty (G ≃* OrderThirtyTwoRankModel j) := by
    obtain ⟨j, hj, hk⟩ := orderThirtyTwo_match_root p
    change (orderThirtyTwoRankChart j).parent = p.val.1 at hj
    change (orderThirtyTwoRankChart j).assignment =
      order32StateAssignment (order32OrbitRepresentative p.val.1 p.val.2) at hk
    have u : G ≃* OrderThirtyTwoRankModel j := by
      change G ≃* OrderThirtyTwoModel (orderThirtyTwoRankChart j).parent (orderThirtyTwoRankChart j).assignment
      rw [hj, hk]
      exact e
    exact ⟨j, ((Group.rank_congr u).trans (orderThirtyTwoRankModel_rank j)).symm, hj, ⟨u⟩⟩
  by_cases hR : Group.rank G ≤ 3
  · obtain ⟨p, ⟨e⟩⟩ := order_thirty_two_unmarked_root_cover G hG
    obtain ⟨j, hj, _, e⟩ := h p e
    exact ⟨j, hj, Or.inl (hj.trans_le hR), e⟩
  · have hR' : Group.rank G = 4 := by omega
    obtain ⟨p, ⟨e⟩⟩ := order_thirty_two_high_rank_unmarked_root_cover G hG (by rw [hR'])
    let q : Order32UnmarkedRootIndex := ⟨⟨7, p.val⟩, p.property⟩
    obtain ⟨j, hj, hje, e⟩ := h q e
    exact ⟨j, hj, Or.inr ⟨hj.trans hR', hje⟩, e⟩

end Erdos1160

/-- info: 'Erdos1160.order_thirty_two_low_rank_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_thirty_two_low_rank_chart_cover
