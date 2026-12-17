module

public import Erdos1160.HigherProjectiveSpecialLinearTail
import all Erdos1160.HighSocleExcessTail
import all Erdos1160.ChiefFactorLogBound
import Erdos1160.ProductSocleCensusArithmetic
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Direct products of projective special linear terminals of unrestricted rank -/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

/-- A terminal is an actual direct product of higher-dimensional projective special linear groups. -/
def IsHigherProjectiveSpecialLinearProduct (D : FiniteGrp.{0}) : Prop :=
  ∃ k, ∃ F : Fin k → FiniteGrp.{0}, (∀ i, IsHigherProjectiveSpecialLinearType (F i)) ∧ Nonempty ((∀ i, F i) ≃* D)

private theorem isHigherProjectiveSpecialLinearProduct_of_equiv {D E : FiniteGrp.{0}} (e : D ≃* E)
    (h : IsHigherProjectiveSpecialLinearProduct D) : IsHigherProjectiveSpecialLinearProduct E := by
  obtain ⟨k, F, hF, ⟨u⟩⟩ := h
  exact ⟨k, F, hF, ⟨u.trans e⟩⟩

theorem isHigherProjectiveSpecialLinearProduct_mulEquiv_iff (D E : FiniteGrp.{0}) (e : D ≃* E) :
    IsHigherProjectiveSpecialLinearProduct D ↔ IsHigherProjectiveSpecialLinearProduct E :=
  ⟨isHigherProjectiveSpecialLinearProduct_of_equiv e, isHigherProjectiveSpecialLinearProduct_of_equiv e.symm⟩

private theorem sum_geometric_le_succ_pow (a w : ℕ) : ∑ j ∈ range (w + 1), a ^ j ≤ (a + 1) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ a, pow_succ (a + 1), Nat.mul_add, Nat.mul_one]
    exact (Nat.add_le_add ih (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_succ a) w))).trans_eq (add_comm _ _)

/-- The sum over the lengths and ordered field parameters fits the ordinary chief-factor envelope. -/
theorem gWith_higherProjectiveSpecialLinearProduct_le {d : ℕ} (hd : 0 < d) :
    gWith IsHigherProjectiveSpecialLinearProduct d ≤ d ^ (2 * d.primeFactorsList.length) := by
  classical
  let w := d.primeFactorsList.length
  let B := Fin (d - 1) × Fin (d - 1)
  let I := Σ k : Fin (w + 1), Fin k.val → B
  let P (j : I) (G : FiniteGrp.{0}) := ∃ F : Fin j.1.val → FiniteGrp.{0},
    (∀ i, IsProjectiveSpecialLinearModel ((j.2 i).1.val + 2) ((j.2 i).2.val + 2) (F i)) ∧ Nonempty ((∀ i, F i) ≃* G)
  have hcover : gWith IsHigherProjectiveSpecialLinearProduct d ≤ ∑ j, gWith (P j) d := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G hG ⟨k, F, hF, ⟨e⟩⟩
    choose r q hr hq hM using hF
    have he : (∏ i, Nat.card (F i)) = d := by
      rw [← Nat.card_pi]
      exact (Nat.card_congr e.toEquiv).trans hG
    have hparam (i : Fin k) : r i ≤ Nat.card (F i) ∧ q i ≤ Nat.card (F i) := by
      obtain ⟨K, f, hK, ⟨u⟩⟩ := hM i
      let : Field K := f
      let : Finite K := (Nat.card_pos_iff.mp (show 0 < Nat.card K by have := hq i; omega)).2
      have hh := projectiveSpecialLinear_parameters_le_card (r i) (by have := hr i; omega) K
      rwa [Nat.card_congr u.toEquiv, hK] at hh
    have hk : k ≤ w := by
      calc
        k = ∑ _ : Fin k, 1 := by simp
        _ ≤ ∑ i, (Nat.card (F i)).primeFactorsList.length := by
          apply sum_le_sum
          intro i _
          have hsize := hparam i
          exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by have := hr i; omega))
        _ = w := by rw [← primeFactorsList_length_prod_of_pos _ (fun _ => Nat.card_pos), he]
    have hsize (i : Fin k) : Nat.card (F i) ≤ d :=
      Nat.le_of_dvd hd (he ▸ dvd_prod_of_mem (fun j => Nat.card (F j)) (mem_univ i))
    let x (i : Fin k) : B :=
      (⟨r i - 2, by have := (hparam i).1.trans (hsize i); have := hr i; omega⟩,
        ⟨q i - 2, by have := (hparam i).2.trans (hsize i); have := hq i; omega⟩)
    refine ⟨⟨⟨k, by omega⟩, x⟩, F, ?_, ⟨e⟩⟩
    intro i
    change IsProjectiveSpecialLinearModel (r i - 2 + 2) (q i - 2 + 2) (F i)
    simpa only [Nat.sub_add_cancel (by have := hr i; omega : 2 ≤ r i), Nat.sub_add_cancel (hq i)] using hM i
  have hone (j : I) : gWith (P j) d ≤ 1 := by
    apply (Set.ncard_le_one_iff (classesWith_finite _ d)).mpr
    rintro _ _ ⟨G, ⟨_, F, hF, ⟨e⟩⟩, rfl⟩ ⟨H, ⟨_, K, hK, ⟨u⟩⟩, rfl⟩
    have hFK (i : Fin j.1.val) : Nonempty (F i ≃* K i) :=
      projectiveSpecialLinearModel_mulEquiv_of_parameters (by omega) (hF i) (hK i)
    exact (cls_eq_iff _ _).mpr ⟨(e.symm.trans (MulEquiv.piCongrRight fun i => (hFK i).some)).trans u⟩
  have hbase : (d - 1) ^ 2 + 1 ≤ d ^ 2 := by
    have he : d - 1 + 1 = d := Nat.sub_add_cancel hd
    nlinarith only [congrArg (· ^ 2) he, Nat.zero_le (d - 1)]
  calc
    _ ≤ ∑ j, gWith (P j) d := hcover
    _ ≤ ∑ _ : I, 1 := sum_le_sum fun j _ => hone j
    _ = ∑ j ∈ range (w + 1), ((d - 1) ^ 2) ^ j := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, I, B, Fintype.card_sigma,
        Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_id, pow_two]
      exact Fin.sum_univ_eq_sum_range _ _
    _ ≤ ((d - 1) ^ 2 + 1) ^ w := sum_geometric_le_succ_pow _ _
    _ ≤ (d ^ 2) ^ w := Nat.pow_le_pow_left hbase w
    _ = _ := (pow_mul d 2 w).symm

theorem binaryPartAtMostOddSquare_higherProjectiveSpecialLinearProduct {D : FiniteGrp.{0}}
    (h : IsHigherProjectiveSpecialLinearProduct D) : BinaryPartAtMostOddSquare (Nat.card D) := by
  classical
  obtain ⟨k, F, hF, ⟨e⟩⟩ := h
  have hs (i : Fin k) : BinaryPartAtMostOddSquare (Nat.card (F i)) := by
    obtain ⟨r, q, hr, hq, K, f, hK, ⟨u⟩⟩ := hF i
    let : Field K := f
    let : Finite K := (Nat.card_pos_iff.mp (show 0 < Nat.card K by omega)).2
    rw [← Nat.card_congr u.toEquiv]
    exact binaryPartAtMostOddSquare_projectiveSpecialLinear r hr K
  rw [← Nat.card_congr e.toEquiv, Nat.card_pi]
  apply Finset.prod_induction (p := BinaryPartAtMostOddSquare)
  · exact fun _ _ => BinaryPartAtMostOddSquare.mul
  · simp [BinaryPartAtMostOddSquare, oddPart]
  · exact fun i _ => hs i

end Erdos1160
