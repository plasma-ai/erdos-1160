module

public import Erdos1160.OrderSixteenOuterModelData
public import Erdos1160.InnerAutomorphismQuotient
import Mathlib.Tactic.FinCases

/-!
# Order-sixteen nonabelian model parameters

The table certificates give bounds on the center and representatives for
involutive outer automorphisms. A coloring bounds all elementary subgroups
of the outer automorphism group by eight elements.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace Erdos1160

open Subgroup

namespace OrderSixteenOuterData

private def toModel (i : Fin 9) (x : Label) : OrderSixteenNonabelianModel i := x

private def toLabel (i : Fin 9) (x : OrderSixteenNonabelianModel i) : Label := x

private theorem model_map_pow (i : Fin 9) (f : MulAut (OrderSixteenNonabelianModel i))
    (x : Label) (n : ℕ) : f (power i x n) = power i (f x) n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih =>
    exact (f.map_mul (toModel i x) (toModel i (power i x n))).trans
      (congrArg (fun y : OrderSixteenNonabelianModel i => f (toModel i x) * y) ih)

private theorem model_eval_eq (i : Fin 9) (a : MulAut (OrderSixteenNonabelianModel i)) (x : Label) :
    eval i (fun j => a (gens i j)) x = a x := by
  have h (l : List (Fin 3)) : ((l.map fun j => toLabel i (a (gens i j))).foldr (mul i) 0) =
      a (toModel i ((l.map (gens i)).foldr (mul i) 0)) := by
    induction l with
    | nil => exact a.map_one.symm
    | cons j l ih =>
      exact (congrArg (fun y : OrderSixteenNonabelianModel i => a (gens i j) * y) ih).trans
        (a.map_mul (toModel i (gens i j)) (toModel i ((l.map (gens i)).foldr (mul i) 0))).symm
  exact (h (words i x)).trans (congrArg a (words_eval i x))

private theorem model_ext (i : Fin 9) (a b : MulAut (OrderSixteenNonabelianModel i))
    (h : ∀ t, a (gens i t) = b (gens i t)) : a = b := by
  apply MulEquiv.ext
  intro x
  exact (model_eval_eq i a x).symm.trans
    ((congrArg (fun v => eval i v x) (funext h)).trans (model_eval_eq i b x))

private theorem rel_iff (i : Fin 9) (n : OrderSixteenNonabelianModel i)
    (f g : MulAut (OrderSixteenNonabelianModel i)) :
    rel i n f g ↔ MulAut.conj n * f = g := by
  constructor
  · intro h
    apply model_ext i
    intro t
    change conj i n (f (gens i t)) = g (gens i t)
    exact h t
  · intro h t
    exact DFunLike.congr_fun h (gens i t)

/-- The selected involutive outer coset representatives, as automorphisms. -/
def involutiveRep (i : Fin 9) (r : Rep i) : MulAut (OrderSixteenNonabelianModel i) :=
  { toFun := perm i r
    invFun := permInv i r
    left_inv := fun x => (rep_inverse i r x).1
    right_inv := fun x => (rep_inverse i r x).2
    map_mul' := rep_mul i r }

private theorem base_tests (i : Fin 9) : (tests i).all (checkTest i id) = true := by
  fin_cases i <;> decide +kernel

private theorem model_checks (i : Fin 9) (a : MulAut (OrderSixteenNonabelianModel i)) :
    checksOrder i (fun j => a (gens i j)) ∧
      (tests i).all (checkTest i a) = true := by
  refine ⟨?_, ?_⟩
  · intro t
    obtain ⟨he, hn⟩ := generators_order i t
    constructor
    · rw [← model_map_pow i a, he]
      exact a.map_one
    · intro hk hbad
      apply hn hk
      apply a.injective
      rw [model_map_pow i a, hbad]
      exact a.map_one.symm
  · apply List.all_eq_true.mpr
    rintro ⟨test, x, y⟩ hmem
    cases test with
    | true =>
      change (toLabel i (a (mul i x y)) == mul i (a x) (a y)) = true
      exact beq_iff_eq.mpr (a.map_mul x y)
    | false =>
      have htest := List.all_eq_true.mp (base_tests i) (false, x, y) hmem
      have hne : x ≠ y := bne_iff_ne.mp htest
      change (toLabel i (a x) != toLabel i (a y)) = true
      exact bne_iff_ne.mpr fun h => hne (a.injective h)

/-- Each automorphism with inner square equals a listed representative after
left multiplication by an inner automorphism. -/
theorem involutiveRep_cover (i : Fin 9) (a : MulAut (OrderSixteenNonabelianModel i))
    (h : a ^ 2 ∈ (MulAut.conj : OrderSixteenNonabelianModel i →* _).range) :
    ∃ r : Rep i, involutiveRep i r * a⁻¹ ∈
      (MulAut.conj : OrderSixteenNonabelianModel i →* _).range := by
  let v : Fin 3 → Label := fun j => a (gens i j)
  have hv : ![v 0, v 1, v 2] = v := by
    funext t
    fin_cases t <;> rfl
  have heval : eval i ![v 0, v 1, v 2] = (a : Label → Label) := by
    rw [hv]
    exact funext (model_eval_eq i a)
  obtain ⟨hord, htest⟩ := model_checks i a
  have hc := complete i (v 0) (v 1) (v 2) (by rw [hv]; exact hord)
    (by rw [heval]; exact htest)
  unfold confirmed at hc
  dsimp only at hc
  rw [heval] at hc
  split at hc
  · obtain ⟨n, hn⟩ := h
    apply False.elim
    have hn' : MulAut.conj n = a * a := by simpa only [pow_two] using hn
    exact hc ⟨n, fun t => DFunLike.congr_fun hn' (gens i t)⟩
  · split at hc
    · rename_i hvalid
      let r : Rep i := ⟨entry i (v 0) (v 1) (v 2) % 32 - 1, hvalid⟩
      let n : OrderSixteenNonabelianModel i := Fin.ofNat 16 (entry i (v 0) (v 1) (v 2) / 32)
      have ha : MulAut.conj n * a = involutiveRep i r :=
        (rel_iff i n a (involutiveRep i r)).mp hc
      exact ⟨r, n, by rw [← ha, mul_inv_cancel_right]⟩
    · exact False.elim hc

/-- Distinct representatives of the same color cannot commute modulo inner automorphisms. -/
theorem involutiveRep_color (i : Fin 9) (r s : Rep i) (hcolor : color i r = color i s)
    (hcomm : (involutiveRep i r * involutiveRep i s) / (involutiveRep i s * involutiveRep i r) ∈
      (MulAut.conj : OrderSixteenNonabelianModel i →* _).range) : r = s := by
  let N := OrderSixteenNonabelianModel i
  let a : MulAut N := involutiveRep i r
  let b : MulAut N := involutiveRep i s
  by_contra hne
  obtain ⟨n, hn⟩ := hcomm
  have hne' : MulAut.conj n = a * b / (b * a) := hn
  have he : MulAut.conj n * (b * a) = a * b :=
    (congrArg (fun u : MulAut N => u * (b * a)) hne').trans (div_mul_cancel _ _)
  exact color_obstruction i r s hcolor hne ⟨n, (rel_iff i n (b * a) (a * b)).mpr he⟩

/-- Every elementary subgroup of the outer group has cardinality at most eight. -/
theorem card_elementary_outer_le (i : Fin 9) (H : Subgroup (MulAut (OrderSixteenNonabelianModel i) ⧸
    (MulAut.conj : OrderSixteenNonabelianModel i →* _).range))
    (hH : ∀ a : H, a ^ 2 = 1) : Nat.card H ≤ 8 := by
  let N := OrderSixteenNonabelianModel i
  let I := (MulAut.conj : N →* MulAut N).range
  let π := QuotientGroup.mk' I
  have hcover (a : H) : ∃ r, π (involutiveRep i r) = a.val := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective I a.val
    have hsq : g ^ 2 ∈ I := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (g ^ 2) = 1
      rw [map_pow, hg]
      exact congrArg Subtype.val (hH a)
    obtain ⟨r, hr⟩ := involutiveRep_cover i g hsq
    exact ⟨r, (QuotientGroup.eq_iff_div_mem.mpr hr).trans hg⟩
  let r (a : H) : Rep i := Classical.choose (hcover a)
  have hr (a : H) : π (involutiveRep i (r a)) = a.val := Classical.choose_spec (hcover a)
  have hinv (a : H) : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hH a)
  have hcomm (a b : H) : a * b = b * a := by
    calc
      a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev _ _
      _ = b * a := by rw [hinv, hinv]
  have hinj : Function.Injective (fun a : H => color i (r a)) := by
    intro a b he
    have hd : (involutiveRep i (r a) * involutiveRep i (r b)) /
        (involutiveRep i (r b) * involutiveRep i (r a)) ∈ I := by
      apply QuotientGroup.eq_iff_div_mem.mp
      change π (_ * _) = π (_ * _)
      rw [map_mul, map_mul, hr a, hr b]
      exact congrArg Subtype.val (hcomm a b)
    apply Subtype.ext
    rw [← hr a, ← hr b, involutiveRep_color i _ _ he hd]
  exact (Nat.card_le_card_of_injective _ hinj).trans_eq (Nat.card_fin 8)

end OrderSixteenOuterData

private def tableCentral (i : Fin 9) (a : Fin 16) : Prop :=
  ∀ b, OrderSixteenOuterData.mul i b a = OrderSixteenOuterData.mul i a b

private instance (i : Fin 9) (a : Fin 16) : Decidable (tableCentral i a) :=
  inferInstanceAs (Decidable (∀ b : Fin 16,
    OrderSixteenOuterData.mul i b a = OrderSixteenOuterData.mul i a b))

/-- The center cardinality for each nonabelian table. -/
theorem card_center_orderSixteenNonabelianModel (i : Fin 9) :
    Nat.card (center (OrderSixteenNonabelianModel i)) = orderSixteenNonabelianCenterCount i := by
  let e : center (OrderSixteenNonabelianModel i) ≃ {x : Fin 16 // tableCentral i x} :=
    { toFun := fun x => ⟨OrderSixteenOuterData.toLabel i x.val, Subgroup.mem_center_iff.mp x.property⟩
      invFun := fun x => ⟨OrderSixteenOuterData.toModel i x.val,
        Subgroup.mem_center_iff.mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  fin_cases i <;> decide +kernel

private theorem nonabelian_index_cover (j : Fin 42) : (∀ a, orderSixteenRepCharacter j a = 0) →
    (∀ a b, orderSixteenRepMul j a b = orderSixteenRepMul j b a) ∨
      ∃ i, orderSixteenNonabelianModelIndex i = j := by
  fin_cases j <;> decide +kernel

/-- The nine selected models cover nonabelian groups of order sixteen. -/
theorem order_sixteen_nonabelian_models (N : Type) [Group N] [Finite N]
    (hN : Nat.card N = 16) (hn : ¬ IsMulCommutative N) :
    ∃ i : Fin 9, Nonempty (N ≃* OrderSixteenNonabelianModel i) := by
  obtain ⟨j, ⟨e⟩⟩ := order_sixteen_models N hN
  rcases nonabelian_index_cover j.val j.property with hcomm | ⟨i, hi⟩
  · exact (hn ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul]; exact hcomm _ _)⟩⟩).elim
  · exact ⟨i, ⟨hi.symm ▸ e⟩⟩

/-- The rank-five marking budget with three active quotient directions. -/
theorem order_sixteen_nonabelian_outer_marking_budget :
    5 * (∑ i : Fin 9, orderSixteenInvolutiveOuterCount i ^ 3 *
      orderSixteenNonabelianCenterCount i ^ 15) < 100000000000000 := by
  decide +kernel

end Erdos1160
