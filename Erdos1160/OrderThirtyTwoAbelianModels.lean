module

public import Erdos1160.OrderThirtyTwoPackedRightProducts

import Erdos1160.FrattiniCoordinates
import Erdos1160.OrderThirtyTwoRankCover
import Mathlib.Tactic.FinCases
import all Erdos1160.OrderSixtyFourPackedRootProducts

/-!
# Abelian groups of order thirty-two

The checked order-32 rank cover gives ten eligible abelian charts of rank
at most four. Their right-generator products verify the product models.
The rank-five case is elementary abelian.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The seven products of cyclic groups of order thirty-two. -/
abbrev OrderThirtyTwoAbelianModel (i : Fin 7) : Type :=
  match i.val with
  | 0 => Multiplicative (ZMod 32)
  | 1 => Multiplicative (ZMod 16 × ZMod 2)
  | 2 => Multiplicative (ZMod 8 × ZMod 4)
  | 3 => Multiplicative (ZMod 8 × (Fin 2 → ZMod 2))
  | 4 => Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)
  | 5 => Multiplicative (ZMod 4 × (Fin 3 → ZMod 2))
  | _ => Multiplicative (Fin 5 → ZMod 2)

instance orderThirtyTwoAbelianModelGroup (i : Fin 7) : Group (OrderThirtyTwoAbelianModel i) :=
  match (motive := ∀ i : Fin 7, Group (OrderThirtyTwoAbelianModel i)) i with
  | ⟨0, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 32)))
  | ⟨1, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 16 × ZMod 2)))
  | ⟨2, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 8 × ZMod 4)))
  | ⟨3, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 8 × (Fin 2 → ZMod 2))))
  | ⟨4, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)))
  | ⟨5, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 4 × (Fin 3 → ZMod 2))))
  | ⟨_n + 6, _⟩ => inferInstanceAs (Group (Multiplicative (Fin 5 → ZMod 2)))

local instance orderThirtyTwoAbelianModelFintype (i : Fin 7) : Fintype (OrderThirtyTwoAbelianModel i) :=
  match (motive := ∀ i : Fin 7, Fintype (OrderThirtyTwoAbelianModel i)) i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (ZMod 32))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (ZMod 16 × ZMod 2))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (ZMod 8 × ZMod 4))
  | ⟨3, _⟩ => inferInstanceAs (Fintype (ZMod 8 × (Fin 2 → ZMod 2)))
  | ⟨4, _⟩ => inferInstanceAs (Fintype (ZMod 4 × ZMod 4 × ZMod 2))
  | ⟨5, _⟩ => inferInstanceAs (Fintype (ZMod 4 × (Fin 3 → ZMod 2)))
  | ⟨_n + 6, _⟩ => inferInstanceAs (Fintype (Fin 5 → ZMod 2))

local instance orderThirtyTwoAbelianModelDecidableEq (i : Fin 7) : DecidableEq (OrderThirtyTwoAbelianModel i) :=
  match (motive := ∀ i : Fin 7, DecidableEq (OrderThirtyTwoAbelianModel i)) i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (ZMod 32))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (ZMod 16 × ZMod 2))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (ZMod 8 × ZMod 4))
  | ⟨3, _⟩ => inferInstanceAs (DecidableEq (ZMod 8 × (Fin 2 → ZMod 2)))
  | ⟨4, _⟩ => inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4 × ZMod 2))
  | ⟨5, _⟩ => inferInstanceAs (DecidableEq (ZMod 4 × (Fin 3 → ZMod 2)))
  | ⟨_n + 6, _⟩ => inferInstanceAs (DecidableEq (Fin 5 → ZMod 2))

private def abelianModelOfCode (i : Fin 7) : Fin 32 → OrderThirtyTwoAbelianModel i :=
  match (motive := ∀ i : Fin 7, Fin 32 → OrderThirtyTwoAbelianModel i) i with
  | ⟨0, _⟩ => fun a => Multiplicative.ofAdd (a.val : ZMod 32)
  | ⟨1, _⟩ => fun a => Multiplicative.ofAdd ((a.val : ZMod 16), (a.val / 16 : ℕ))
  | ⟨2, _⟩ => fun a => Multiplicative.ofAdd ((a.val : ZMod 8), (a.val / 8 : ℕ))
  | ⟨3, _⟩ => fun a => Multiplicative.ofAdd ((a.val : ZMod 8), fun j => (a.val / 8 / 2 ^ j.val : ℕ))
  | ⟨4, _⟩ => fun a => Multiplicative.ofAdd ((a.val : ZMod 4), (a.val / 4 : ℕ), (a.val / 16 : ℕ))
  | ⟨5, _⟩ => fun a => Multiplicative.ofAdd ((a.val : ZMod 4), fun j => (a.val / 4 / 2 ^ j.val : ℕ))
  | ⟨_n + 6, _⟩ => fun a => Multiplicative.ofAdd (fun j => (a.val / 2 ^ j.val : ℕ))

private def abelianRow (k : Fin 10) : Fin 90 :=
  ![0, 1, 5, 6, 7, 11, 12, 36, 37, 44] k

private def abelianRowType (k : Fin 10) : Fin 7 :=
  ![3, 1, 2, 1, 0, 4, 3, 4, 2, 5] k

private def abelianRowCode (k : Fin 10) : ℕ :=
  ![0xffbbcdeb38bdab49ca307b9ac5a928398a418820,
    0xdeb38bdab47b9ac5a9289ca30ffbbc398a418820,
    0xffbbcdeb38bdab49ca307b9ac5a928398a418820,
    0xffbbcdeb38bdab49ca307b9ac5a928398a418820,
    0xffbbcdeb38bdab49ca307b9ac5a928398a418820,
    0xdeb38bdab47b9ac5a9289ca30ffbbc398a418820,
    0xef37aad2727b9ac398a4ce3fe8c2f65a92818820,
    0xffbbcdeb38bdab49ca307b9ac5a928398a418820,
    0xe6f59ad2727358b398a4c7fdd8c2f65250f18820,
    0xf6ad2ee6b17ace3728c2e6290feef36a4a162080] k

private def abelianRowCoordinate (k : Fin 10) (a : Fin 32) : OrderThirtyTwoAbelianModel (abelianRowType k) :=
  abelianModelOfCode (abelianRowType k) (Fin.ofNat 32 (abelianRowCode k >>> (5 * a.val)))

private theorem abelianRowCoordinate_injective (k : Fin 10) : Function.Injective (abelianRowCoordinate k) := by
  fin_cases k <;> unfold Function.Injective <;> decide +kernel

private theorem abelianRowCoordinate_surjective (k : Fin 10) : Function.Surjective (abelianRowCoordinate k) := by
  fin_cases k <;> unfold Function.Surjective <;> decide +kernel

private theorem abelianRowCoordinate_one (k : Fin 10) : abelianRowCoordinate k 0 = 1 := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem abelianRowCoordinate_mul_generator (k : Fin 10) :
    ∀ a : Fin 32, ∀ j : OrderSixtyFourGenerators (abelianRow k),
      abelianRowCoordinate k (packedOrder32RightMul (abelianRow k)
        (order32PackedRightProductsCode (abelianRow k)) a j) =
      abelianRowCoordinate k a * abelianRowCoordinate k
        ((orderThirtyTwoRankChart (order64ParentIndex (abelianRow k))).generators j) := by
  fin_cases k <;> decide +kernel

private theorem abelianRow_mulEquiv (k : Fin 10) :
    Nonempty (OrderSixtyFourParent (abelianRow k) ≃* OrderThirtyTwoAbelianModel (abelianRowType k)) := by
  let i := abelianRow k
  let label := order64ParentEquiv i
  let w := order64GeneratorWords i
  let f := abelianRowCoordinate k ∘ label
  have hbij : Function.Bijective f :=
    ⟨(abelianRowCoordinate_injective k).comp label.injective,
      (abelianRowCoordinate_surjective k).comp label.surjective⟩
  have hf₁ : f 1 = 1 := by
    change abelianRowCoordinate k (label 1) = 1
    rw [show label 1 = 0 from orderThirtyTwoTableEquiv_one _ _]
    exact abelianRowCoordinate_one k
  have hstep (a : OrderSixtyFourParent i) (j : OrderSixtyFourGenerators i) :
      f (a * w.generator j) = f a * f (w.generator j) := by
    have hj : label (w.generator j) = (orderThirtyTwoRankChart (order64ParentIndex i)).generators j := by
      change label (label.symm ((orderThirtyTwoRankChart (order64ParentIndex i)).generators j)) = _
      exact label.apply_symm_apply _
    change abelianRowCoordinate k (label (a * w.generator j)) =
      abelianRowCoordinate k (label a) * abelianRowCoordinate k (label (w.generator j))
    rw [hj, ← packedOrder32RightMul_labels i _ (order32PackedRightProductsCode_valid i)]
    exact abelianRowCoordinate_mul_generator k (label a) j
  exact ⟨{ Equiv.ofBijective f hbij with
    map_mul' := map_mul_of_generator_words w.generator w.word w.prod_word f hf₁ hstep }⟩

private def order32PackedWordMul (i : Fin 90) (a b : Fin 32) : Fin 32 :=
  (packedRootProductWalk i (order32PackedRightProductsCode i) 0 a
    ((orderThirtyTwoRankChart (order64ParentIndex i)).words b)).1

private theorem order32PackedWordMul_labels (i : Fin 90) (a b : OrderSixtyFourParent i) :
    order32PackedWordMul i (order64ParentEquiv i a) (order64ParentEquiv i b) =
      order64ParentEquiv i (a * b) := by
  let w := order64GeneratorWords i
  let table := order32PackedRightProductsCode i
  change (packedRootProductWalk i table 0 (order64ParentEquiv i a) (w.word b)).1 = _
  have h := packedRootProductWalk_eq i table 0 (order32PackedRightProductsCode_valid i)
    a 1 (w.word b)
  have h' := congrArg Prod.fst h
  change _ = order64ParentEquiv i (a * 1 * ((w.word b).map w.generator).prod) at h'
  rwa [mul_one, w.prod_word] at h'

private def noncommutingPair (i : Fin 90) : Fin 32 × Fin 32 :=
  let code : ℕ := 0x90240902409024090240902409024090220882408824088220882408822088220882210444104220882210441104411044110422088441100008841104820902400000090240902409024090240908109024204240902409024090240902409000000240902400000000280a02800000
  let n := code >>> (10 * i.val)
  (Fin.ofNat 32 (n / 32), Fin.ofNat 32 n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem abelianRow_or_noncommuting (i : Fin 90) :
    (∃ k, abelianRow k = i) ∨
    order32PackedWordMul i (noncommutingPair i).1 (noncommutingPair i).2 ≠
      order32PackedWordMul i (noncommutingPair i).2 (noncommutingPair i).1 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem exists_packedRow (j : Fin 95) :
    ((orderThirtyTwoRankChart j).rank ≤ 3 ∨
      (orderThirtyTwoRankChart j).rank = 4 ∧ (orderThirtyTwoRankChart j).parent = 7) →
    ∃ i : Fin 90, order64ParentIndex i = j := by
  fin_cases j <;> decide +kernel

/-- Every abelian group of order thirty-two is one of the seven products of
cyclic groups. -/
theorem order_thirty_two_abelian_model_cover (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 32) (hc : ∀ a b : G, a * b = b * a) :
    ∃ i : Fin 7, Nonempty (G ≃* OrderThirtyTwoAbelianModel i) := by
  by_cases hr : Group.rank G ≤ 4
  · obtain ⟨j, _, hj, ⟨e⟩⟩ := order_thirty_two_low_rank_chart_cover G hG hr
    obtain ⟨i, hi⟩ := exists_packedRow j hj
    let v : G ≃* OrderSixtyFourParent i := by
      change G ≃* OrderThirtyTwoRankModel (order64ParentIndex i)
      rw [hi]
      exact e
    rcases abelianRow_or_noncommuting i with ⟨k, rfl⟩ | hne
    · exact ⟨abelianRowType k, (abelianRow_mulEquiv k).map (fun u => v.trans u)⟩
    · exfalso
      let label := order64ParentEquiv i
      let a := label.symm (noncommutingPair i).1
      let b := label.symm (noncommutingPair i).2
      have ha : label a = (noncommutingPair i).1 := label.apply_symm_apply _
      have hb : label b = (noncommutingPair i).2 := label.apply_symm_apply _
      have h := congrArg (fun t : G => label (v t)) (hc (v.symm a) (v.symm b))
      simp only [map_mul, MulEquiv.apply_symm_apply] at h
      apply hne
      rw [← ha, ← hb, order32PackedWordMul_labels, order32PackedWordMul_labels]
      exact h
  · have hp : IsPGroup 2 G := IsPGroup.of_card (n := 5) hG
    have hd := (frattini G).card_quotient_dvd_card
    rw [card_frattini_quotient_two_pow_rank hp, hG] at hd
    have hle := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp
      (show 2 ^ Group.rank G ∣ 2 ^ 5 from hd)
    have hr₅ : Group.rank G = 5 := by omega
    have hidx : (frattini G).index = 32 := by
      rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr₅]
      rfl
    have hcard := (frattini G).card_mul_index
    rw [hidx, hG] at hcard
    have hbot : frattini G = ⊥ := by
      by_contra h
      have hgt := (frattini G).one_lt_card_iff_ne_bot.mpr h
      omega
    obtain ⟨v⟩ := frattini_binary_coordinates hp
    have v₅ : (G ⧸ frattini G) ≃* OrderThirtyTwoAbelianModel 6 := by
      change (G ⧸ frattini G) ≃* Multiplicative (Fin 5 → ZMod 2)
      rw [← hr₅]
      exact v
    exact ⟨6, ⟨QuotientGroup.quotientBot.symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hbot.symm).trans v₅)⟩⟩

end Erdos1160

/-- info: 'Erdos1160.order_thirty_two_abelian_model_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_thirty_two_abelian_model_cover
