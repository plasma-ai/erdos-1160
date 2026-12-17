module

public import Erdos1160.BinarySquareBasisSupport
public import Erdos1160.HigmanClassTwo
import all Erdos1160.BinarySquareBasisSupport
import all Erdos1160.FrattiniCoordinates
import all Erdos1160.FrattiniSquareParent
import Erdos1160.HigmanWordMul
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.HigmanCount
import Mathlib.Data.Finset.Prod

@[expose] public section

open Subgroup

namespace Erdos1160

open Higman

private abbrev OffDiag (d : ℕ) := {p : Fin d × Fin d // p.1 ≠ p.2}
private abbrev Code (d : ℕ) := OffDiag d → ZMod 2

private def sparseCoefficients {d : ℕ} (c : Code d) (p : Idx d) : Fin d → ZMod 2 :=
  if h : p.1.1 = p.1.2 then Pi.single p.1.1 1 else fun i =>
    if i = p.1.1 then c ⟨p.1,h⟩ else
      if i = p.1.2 then c ⟨(p.1.2,p.1.1),Ne.symm h⟩ else 0

private theorem singleton_word {G : Type*} [Group G] {d : ℕ} (x : Fin d → G) (i : Fin d) :
    bitWord x (Pi.single i 1) = x i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht : Fin.tail (Pi.single 0 1 : Fin (d + 1) → ZMod 2) = 0 := by
        funext j
        simp [Fin.tail]
      simp [bitWord, ht, show (1 : ZMod 2).val = 1 by decide]
    · have ht : Fin.tail (Pi.single j.succ 1 : Fin (d + 1) → ZMod 2) = Pi.single j 1 := by
        funext k
        simp [Fin.tail, Pi.single_apply]
      simp [bitWord, ht, ih, Function.comp_def]

private theorem chart_of_marked_squares {G : Type*} [Group G] [Finite G] {d : ℕ}
    (x : Fin d → G) (hgen : closure (Set.range x) = ⊤) (hG : Nat.card G = 2 ^ (2 * d))
    (ι : Multiplicative (Fin d → ZMod 2) →* G)
    (hC : ∀ w g, Commute (ι (Multiplicative.ofAdd w)) g) (b : Idx d → Fin d → ZMod 2)
    (hdiag : ∀ i : Fin d, x i ^ 2 = ι (Multiplicative.ofAdd (b ⟨(i,i),le_rfl⟩)))
    (hswap : ∀ p : Idx d, p.1.1 < p.1.2 → x p.1.1 * x p.1.2 =
      x p.1.2 * x p.1.1 * ι (Multiplicative.ofAdd (b p))) : Nonempty (HG b ≃* G) := by
  let C (w : Fin d → ZMod 2) := ι (Multiplicative.ofAdd w)
  have hCadd (x y : Fin d → ZMod 2) : C (x + y) = C x * C y := map_mul ι _ _
  let F : HG b →* G :=
    { toFun := fun z => bitWord x z.v * C z.w
      map_one' := by simp [one_def, C]
      map_mul' := fun X Y => by
        let q := beta b X.v Y.v
        have hword := bitWord_mul_of_coefficients ι hC x b hdiag hswap X.v Y.v
        change bitWord x (X.v + Y.v) * C (X.w + Y.w + q) =
          (bitWord x X.v * C X.w) * (bitWord x Y.v * C Y.w)
        calc
          _ = bitWord x (X.v + Y.v) * (C (X.w + Y.w) * C q) := by rw [hCadd]
          _ = (bitWord x (X.v + Y.v) * C q) * (C X.w * C Y.w) := by
            rw [← (hC q (C (X.w + Y.w))).eq, hCadd]
            simp only [mul_assoc, C]
          _ = (bitWord x X.v * bitWord x Y.v) * (C X.w * C Y.w) := by
            change (bitWord x (X.v + Y.v) * ι (Multiplicative.ofAdd (beta b X.v Y.v))) * _ = _
            rw [← hword]
          _ = bitWord x X.v * (bitWord x Y.v * C X.w) * C Y.w := by simp only [mul_assoc]
          _ = bitWord x X.v * (C X.w * bitWord x Y.v) * C Y.w := by rw [(hC X.w _).eq]
          _ = _ := by simp only [mul_assoc] }
  have hsur : Function.Surjective F := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hgen, closure_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨Pi.single i 1,0⟩,?_⟩
    change bitWord x (Pi.single i 1) * ι 1 = _
    rw [singleton_word, map_one, mul_one]
  exact ⟨MulEquiv.ofBijective F ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hsur, (card_HG b).trans (by simpa only [two_mul] using hG.symm)⟩)⟩

/-- The chosen square roots give one binary coefficient for each ordered pair of
distinct generators. -/
private theorem exists_sparse_chart {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hG : Nat.card G = 2 ^ (2 * d)) (hr : Group.rank G = d)
    (hQ : HasCentralElementarySquares G) (hn : NoSameFrattiniParent G) :
    ∃ c : Code d, Nonempty (HG (sparseCoefficients c) ≃* G) := by
  let hp := IsPGroup.of_card (p := 2) (n := 2 * d) hG
  have hΦ := (card_frattini_of_two_pow_card (n := 2 * d) hG).2
  rw [hr, show 2 * d - d = d by omega] at hΦ
  have hc : frattini G ≤ center G := (frattini_eq_square_closure hp) ▸ hQ.1
  have he : ∀ z : frattini G, z ^ 2 = 1 := (frattini_eq_square_closure hp) ▸ hQ.2
  obtain ⟨x,e,hs⟩ := exists_binary_square_coordinates hp d hΦ he
  let ι := (frattini G).subtype.comp e.symm.toMonoidHom
  let b (p : Fin d × Fin d) : Fin d → ZMod 2 :=
    (e ⟨classTwoSwap (x p.1) (x p.2), elementary_swap_mem hp _ _⟩).toAdd
  let c (p : OffDiag d) : ZMod 2 :=
    if p.1.1 < p.1.2 then b p.1 p.1.1 else b p.1.swap p.1.1
  refine ⟨c, chart_of_marked_squares x (square_basis_generates hp hn x e hs) hG ι ?_ _ ?_ ?_⟩
  · intro w g
    exact (mem_center_iff.mp (hc (e.symm (Multiplicative.ofAdd w)).property) g).symm
  · intro j
    rw [sparseCoefficients, dite_eq_left rfl]
    change x j ^ 2 = (e.symm (Multiplicative.ofAdd (Pi.single j 1)) : frattini G)
    rw [← hs, e.symm_apply_apply]
    rfl
  · intro p hlt
    have hb : sparseCoefficients c p = b p.1 := by
      funext i
      rw [sparseCoefficients, dite_eq_right hlt.ne]
      by_cases hi : i = p.1.1
      · subst i
        simp [c, hlt]
      by_cases hi' : i = p.1.2
      · subst i
        simp [c, hi, hlt.not_gt]
      simp only [ite_eq_right hi, ite_eq_right hi']
      exact (square_basis_support hp hn hr x e hs _ _ i (Ne.symm hi) (Ne.symm hi')).symm
    rw [hb]
    have heq : ι (Multiplicative.ofAdd (b p.1)) = classTwoSwap (x p.1.1) (x p.1.2) := by
      change ((e.symm (e ⟨_,_⟩) : frattini G) : G) = _
      rw [e.symm_apply_apply]
    rw [heq]
    exact (classTwoSwap_mul_right _ _).symm.trans
      ((mem_center_iff.mp (hc (elementary_swap_mem hp _ _)) _).symm)

private theorem card_offDiag (d : ℕ) : Nat.card (OffDiag d) = d * (d - 1) := by
  let s := (Finset.univ : Finset (Fin d)).offDiag
  let e : OffDiag d ≃ s :=
    { toFun := fun p => ⟨p.1, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, p.2⟩⟩
      invFun := fun p => ⟨p.1, (Finset.mem_offDiag.mp p.2).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [s, Finset.offDiag_card, Nat.mul_sub_one]

/-- Square-basis groups with no same-Frattini parent are covered by a binary
catalogue of size at most `2 ^ (d * (d - 1))`. -/
theorem sparse_square_quotient_classes_le_uniform (d : ℕ) :
    gWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = d ∧ NoSameFrattiniParent G)
      (2 ^ (2 * d)) ≤ 2 ^ (d * (d - 1)) := by
  let model (c : Code d) := cls (FiniteGrp.of (HG (sparseCoefficients c)))
  have hc : classesWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = d ∧
      NoSameFrattiniParent G) (2 ^ (2 * d)) ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG,hQ,hr,hn⟩,rfl⟩
    obtain ⟨c,h⟩ := exists_sparse_chart hG hr hQ hn
    exact ⟨c, (cls_eq_iff _ _).mpr h⟩
  have hn : Nat.card (Code d) = 2 ^ (d * (d - 1)) := by
    rw [Nat.card_fun, Nat.card_zmod, card_offDiag]
  have hsize := Nat.card_le_card_of_surjective (Set.rangeFactorization model) Set.rangeFactorization_surjective
  rw [Nat.card_coe_set_eq] at hsize
  exact (Set.ncard_le_ncard hc (Set.finite_range model)).trans (hsize.trans_eq hn)

/-- The rank-five specialization of the sparse square catalogue. -/
theorem sparse_square_quotient_classes_le :
    gWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = 5 ∧ NoSameFrattiniParent G)
      1024 ≤ 2 ^ 20 := by
  simpa only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow] using
    sparse_square_quotient_classes_le_uniform 5

end Erdos1160

/-- info: 'Erdos1160.sparse_square_quotient_classes_le_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sparse_square_quotient_classes_le_uniform
