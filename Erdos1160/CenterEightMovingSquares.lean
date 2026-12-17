module

public import Erdos1160.Order32FrattiniCentralQuotient
public import Erdos1160.Order1024CenterEightHigherRankCount
import all Erdos1160.ElementaryExtensionNormalizedSquareCount
import all Erdos1160.RankFiveNonabelianFrattiniCount
import Erdos1160.ElementaryFrattiniSquareAction

/-!
# Normalizing the five squares when the kernel has moving elementary center
-/

@[expose] public section

set_option autoImplicit false

open Finset GroupExtension Subgroup

namespace Erdos1160

private def centerMoves {N : Type} [Group N] (α : MulAut N) : Prop := ∃ z : center N, α (z : N) ≠ z

private theorem normalized_square_at_moving_center {N : Type} [Group N] [Finite N] (α : MulAut N)
    (hz : Nat.card (center N) = 8) (he : ∀ z : center N, z ^ 2 = 1) (hm : centerMoves α) :
    ∃ A : Set N, Nat.card A ≤ 2 ∧ ∀ a : N, MulAut.conj a = α ^ 2 → α a = a →
      ∃ z : center N, (z : N) * α (z : N) * a ∈ A := by
  by_cases ha : α ^ 2 ∈ (MulAut.conj : N →* MulAut N).range
  · let hα := elementaryCenter_action_sq_eq_id ha
    obtain ⟨A, hA, hn⟩ := exists_normalized_elementary_square_set α hα
    let F := elementaryFixedCenter α
    let K := F.subgroupOf (center N)
    let ν := elementaryCenterNorm α hα
    obtain ⟨z, hmove⟩ := hm
    have hK : K ≠ ⊤ := by
      intro ht
      have hh : z ∈ K := ht ▸ mem_top _
      exact hmove hh.2
    have hsmall : 2 * Nat.card F ≤ 8 := by
      have hmul := Nat.mul_le_mul_right (Nat.card K) (Subgroup.one_lt_index_of_ne_top hK)
      rw [K.index_mul_card, hz, Nat.card_congr (subgroupOfEquivOfLe (show F ≤ center N from inf_le_left)).toEquiv] at hmul
      exact hmul
    have htwo : 2 ≤ Nat.card ν.range := by
      apply ν.range.one_lt_card_iff_ne_bot.mpr
      intro ht
      have h : ν z ∈ ν.range := ⟨z, rfl⟩
      rw [ht, Subgroup.mem_bot] at h
      have hprod := congrArg (fun w : F => (w : N)) h
      change (z : N) * α (z : N) = 1 at hprod
      have hs := congrArg (fun w : center N => (w : N)) (he z)
      change (z : N) ^ 2 = 1 at hs
      apply hmove
      apply mul_left_cancel (a := (z : N))
      exact hprod.trans (by simpa only [pow_two] using hs.symm)
    have hindex := Nat.mul_le_mul_right ν.range.index htwo
    rw [ν.range.card_mul_index] at hindex
    change 2 * ν.range.index ≤ Nat.card F at hindex
    refine ⟨A, hA.trans ?_, hn⟩
    change ν.range.index ≤ 2
    omega
  · refine ⟨∅, ?_, fun a hconj _ => (ha ⟨a, hconj⟩).elim⟩
    let : IsEmpty (∅ : Set N) := ⟨fun a => a.property⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

private noncomputable def shearVector (s : Finset (Fin 5)) (p : Fin 5) (x : BinaryFive) : BinaryFive :=
  Multiplicative.ofAdd (x.toAdd + Pi.single p (∑ i ∈ s, x.toAdd i))

private theorem shearVector_mul (s : Finset (Fin 5)) (p : Fin 5) (x y : BinaryFive) :
    shearVector s p (x * y) = shearVector s p x * shearVector s p y := by
  apply Multiplicative.toAdd.injective
  change (x.toAdd + y.toAdd) + Pi.single p (∑ i ∈ s, (x.toAdd i + y.toAdd i)) =
    (x.toAdd + Pi.single p _) + (y.toAdd + Pi.single p _)
  rw [sum_add_distrib, Pi.single_add]
  abel

private theorem shearVector_twice (s : Finset (Fin 5)) (p : Fin 5) (hp : p ∉ s) (x : BinaryFive) :
    shearVector s p (shearVector s p x) = x := by
  have hsum : ∑ i ∈ s, (shearVector s p x).toAdd i = ∑ i ∈ s, x.toAdd i := by
    apply sum_congr rfl
    intro i hi
    have hne : i ≠ p := fun h => hp (h ▸ hi)
    simp [shearVector, Pi.single_eq_of_ne hne]
  apply Multiplicative.toAdd.injective
  change (x.toAdd + Pi.single p _) + Pi.single p (∑ i ∈ s, (shearVector s p x).toAdd i) = x.toAdd
  rw [hsum, add_assoc]
  funext j
  change _ + ((_ : Fin 5 → ZMod 2) j + _) = _
  rw [CharTwo.add_self_eq_zero, add_zero]

private noncomputable def movingBasisChange (s : Finset (Fin 5)) (p : Fin 5) (hp : p ∉ s) : BinaryFive ≃* BinaryFive where
  toFun := shearVector s p
  invFun := shearVector s p
  left_inv := shearVector_twice s p hp
  right_inv := shearVector_twice s p hp
  map_mul' := shearVector_mul s p

private theorem movingBasisChange_vector (s : Finset (Fin 5)) (p : Fin 5) (hp : p ∉ s) (i : Fin 5) :
    movingBasisChange s p hp (if i ∈ s then binaryFiveVector p * binaryFiveVector i else binaryFiveVector i) =
      binaryFiveVector i := by
  have h : shearVector s p (binaryFiveVector i) =
      (if i ∈ s then binaryFiveVector p * binaryFiveVector i else binaryFiveVector i) := by
    apply Multiplicative.toAdd.injective
    by_cases hi : i ∈ s <;> simp [shearVector, binaryFiveVector, hi, add_comm, Pi.single_apply]
  exact h ▸ shearVector_twice s p hp (binaryFiveVector i)

/-- Replacing center-fixing generators by their products with one moving generator
lets all five squares use the fixed-center quotient by the norm. -/
private theorem centerEight_marked_rank_five_moving_le {N : Type} [Group N] [Finite N]
    (α : Fin 5 → MulAut N) (hz : Nat.card (center N) = 8) (he : ∀ z : center N, z ^ 2 = 1)
    (hm : ∃ p, centerMoves (α p)) : gWith (MarkedRankFiveExtension α) 1024 ≤ 2 ^ 5 * 8 ^ 10 := by
  classical
  obtain ⟨p, hp⟩ := hm
  let s := univ.filter (fun i => ¬ centerMoves (α i))
  have hs (i : Fin 5) : i ∈ s ↔ ¬ centerMoves (α i) := by simp [s]
  have hps : p ∉ s := fun h => (hs p).mp h hp
  let β (i : Fin 5) := if i ∈ s then α p * α i else α i
  have hβ (i : Fin 5) : centerMoves (β i) := by
    by_cases h : i ∈ s
    · obtain ⟨z, hz'⟩ := hp
      have hfixed : α i (z : N) = z := by by_contra hn; exact (hs i).mp h ⟨z, hn⟩
      exact ⟨z, by simpa only [β, ite_eq_left h, MulAut.mul_apply, hfixed] using hz'⟩
    · simpa only [β, ite_eq_right h] using Classical.byContradiction (fun hn => h ((hs i).mpr hn))
  choose A hA hnorm using fun i => normalized_square_at_moving_center (β i) hz he (hβ i)
  have h := gWith_elementary_extension_chart_normalized_square_le
    (MarkedRankFiveExtension α) 1024 β A (Q := BinaryFive) (by
      rintro P _ ⟨S, x, hx, hα⟩
      let T := remarkExtensionQuotient S (movingBasisChange s p hps)
      let y (i : Fin 5) := if i ∈ s then x p * x i else x i
      have hy (i : Fin 5) : T.rightHom (y i) = binaryFiveVector i := by
        change movingBasisChange s p hps (S.rightHom (y i)) = _
        have hproj : S.rightHom (y i) = if i ∈ s then binaryFiveVector p * binaryFiveVector i else binaryFiveVector i := by
          by_cases hi : i ∈ s <;> simp [y, hi, hx]
        rw [hproj, movingBasisChange_vector]
      have hact (i : Fin 5) : T.conjAct (y i) = β i := by
        dsimp only [T]
        rw [remarkExtensionQuotient_conjAct]
        by_cases hi : i ∈ s <;> simp [y, β, hi, hα]
      have hsq (i : Fin 5) := exists_elementaryExtension_lift_with_normalized_square T (y i) (β i) (hact i)
        (binaryFive_square (T.rightHom (y i))) (A i) (hnorm i)
      choose v hv hvact hvsq using hsq
      exact ⟨T, v, elementaryExtensionWord_bijective_of_binary_lifts T v (fun i => (hv i).trans (hy i)),
        hvact, hvsq, fun _ _ => mul_comm _ _⟩)
  have hprod : (∏ i : Fin 5, Nat.card (A i)) ≤ 2 ^ 5 :=
    (prod_le_prod (fun i _ => hA i)).trans_eq (by simp)
  rw [hz, show Fintype.card (ElementarySwapPosition (Fin 5)) = 10 by decide +kernel] at h
  exact h.trans (Nat.mul_le_mul_right _ hprod)

/-- In an actual rank-five Frattini extension of this type, some lift moves the center. -/
private theorem centerEight_rank_five_marked_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (hz : Nat.card (center N) = 8) (he : ∀ z : center N, z ^ 2 = 1)
    (α : Fin 5 → MulAut N) : gWith (fun P => Group.rank P = 5 ∧ MarkedRankFiveExtension α P) 1024 ≤
      2 ^ 5 * 8 ^ 10 := by
  classical
  by_cases hmove : ∃ p, centerMoves (α p)
  · exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans
      (centerEight_marked_rank_five_moving_le α hz he hmove)
  have hempty : classesWith (fun P => Group.rank P = 5 ∧ MarkedRankFiveExtension α P) 1024 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨P, ⟨hP, hr, S, x, hx, hact⟩, _⟩
    have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
    have hle : frattini P ≤ S.rightHom.ker := frattini_le_normal_of_squares_mem hp _ (fun y => by
      rw [MonoidHom.mem_ker, map_pow, binaryFive_square])
    have hc : Nat.card S.inl.range = 32 :=
      (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm.trans hN
    have hΦcard : Nat.card (frattini P) = 32 := by
      have hh := (frattini P).card_mul_index
      rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at hh
      omega
    have hΦ : S.inl.range = frattini P := by
      rw [← S.range_inl_eq_ker_rightHom] at hle
      exact (eq_of_le_of_card_ge hle (hc.trans hΦcard.symm).le).symm
    have hnc : ¬ IsMulCommutative N := by
      intro hcomm
      let := hcomm
      rw [Subgroup.center_eq_top, Subgroup.card_top, hN] at hz
      contradiction
    apply false_of_noncommutative_order32_elementary_center_fixed_by_lifts S x hp hΦ
      (elementaryExtensionWord_bijective_of_binary_lifts S x hx).surjective hN hz hnc he
    intro i z
    rw [hact i]
    by_contra hh
    exact hmove ⟨i, z, hh⟩
  simp [gWith, hempty]

end Erdos1160
