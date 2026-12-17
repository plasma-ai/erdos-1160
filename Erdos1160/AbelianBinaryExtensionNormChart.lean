module

public import Erdos1160.ElementaryExtensionChartCount
import Erdos1160.FrattiniKernelSquareSubgroupAction
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Counts for abelian kernels with prescribed lift squares

For each pair of marked lifts the two swap norm equations determine a
fibre of the pair of norm homomorphisms.
-/

@[expose] public section

open GroupExtension Subgroup
open scoped BigOperators

namespace Erdos1160

private def abelianActionNorm {N : Type} [CommGroup N] (α : MulAut N) : N →* N where
  toFun x := x * α x
  map_one' := by simp
  map_mul' x y := by simp only [map_mul]; ac_rfl

private theorem card_abelian_norm_fibre_le {N M : Type}
    [CommGroup N] [Group M] [Finite N] (f : N →* M) (t : M) :
    Nat.card {b : N // f b = t} ≤ Nat.card f.ker := by
  by_cases h : Nonempty {b : N // f b = t}
  · obtain ⟨⟨b, rfl⟩⟩ := h
    exact (Nat.card_congr (MonoidHom.fiberEquivKer f b)).le
  · let : IsEmpty {b : N // f b = t} := not_nonempty_iff.mp h
    simp

/-- After fixing the squares, the marked swaps contribute at most the
product of the orders of the intersections of their two norm kernels. -/
theorem gWith_abelian_norm_chart_le {N Q ι : Type} [CommGroup N] [Group Q]
    [Finite N] [Fintype ι] [LinearOrder ι]
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (α : ι → MulAut N) (A : ι → Set N)
    (hchart : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : ι → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        (∀ i, S.conjAct (x i) = α i) ∧
        (∀ i, ∃ a : A i, x i ^ 2 = S.inl a.val) ∧
        ∀ i j, Commute (S.rightHom (x i)) (S.rightHom (x j))) :
    gWith P n ≤ (∏ i : ι, Nat.card (A i)) *
      (∏ p : ElementarySwapPosition ι, Nat.card {b : N //
        b * α p.val.1 b = 1 ∧ b * α p.val.2 b = 1}) := by
  classical
  let SQ := (i : ι) → A i
  let F (a : SQ) (E : FiniteGrp.{0}) :=
    ∃ (S : GroupExtension N E Q) (x : ι → E),
      Function.Bijective (elementaryExtensionWord S x) ∧
      (∀ i, S.conjAct (x i) = α i) ∧
      (∀ i, x i ^ 2 = S.inl (a i).val) ∧
      ∀ i j, Commute (S.rightHom (x i)) (S.rightHom (x j))
  let C (p : ElementarySwapPosition ι) := {b : N //
    b * α p.val.1 b = 1 ∧ b * α p.val.2 b = 1}
  let : Fintype SQ := Fintype.ofFinite SQ
  have hcover : gWith P n ≤ ∑ a : SQ, gWith (F a) n := by
    apply Higman.gWith_le_sum_of_order_cover
    intro E hE hP
    obtain ⟨S, x, hb, hx, hs, hc⟩ := hchart E hE hP
    choose a ha using hs
    exact ⟨a, S, x, hb, hx, ha, hc⟩
  have hF (a : SQ) : gWith (F a) n ≤ ∏ p : ElementarySwapPosition ι, Nat.card (C p) := by
    let f (p : ElementarySwapPosition ι) :=
      (abelianActionNorm (α p.val.1)).prod (abelianActionNorm (α p.val.2))
    let v (p : ElementarySwapPosition ι) :=
      (α p.val.2 (a p.val.1).val / (a p.val.1).val,
        (a p.val.2).val / α p.val.1 (a p.val.2).val)
    let B (p : ElementarySwapPosition ι) : Set N := {b | f p b = v p}
    have hdata := gWith_elementary_extension_chart_le (Q := Q) (F a) n α
      (fun i => ({(a i).val} : Set N)) B
    have hF' : gWith (F a) n ≤ ∏ p : ElementarySwapPosition ι, Nat.card (B p) := by
      calc
        _ ≤ (∏ i : ι, Nat.card ({(a i).val} : Set N)) * (∏ p, Nat.card (B p)) := hdata (by
          rintro E _ ⟨S, x, hb, hx, hs, hc⟩
          refine ⟨S, x, hb, hx, fun i => ⟨⟨(a i).val, rfl⟩, hs i⟩, ?_⟩
          rintro ⟨⟨i, j⟩, hij⟩
          have hmem : x j * x i * (x i * x j)⁻¹ ∈ S.inl.range := by
            rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
              (hc j i).eq, mul_inv_cancel]
          obtain ⟨b, hb'⟩ := hmem
          have hswap : x j * x i = S.inl b * (x i * x j) := by
            rw [hb', inv_mul_cancel_right]
          have hswap' : x i * x j = S.inl b⁻¹ * (x j * x i) := by
            rw [hswap, map_inv, inv_mul_cancel_left]
          have hn := frattini_extension_swap_norm S (x i) (x j) _ b (hs i) hswap
          have hn' := frattini_extension_swap_norm S (x j) (x i) _ b⁻¹ (hs j) hswap'
          rw [hx, hx] at hn
          rw [hx, hx, map_inv] at hn'
          refine ⟨⟨b, Prod.ext ?_ ?_⟩, hswap⟩
          · change b * α i b = α j (a i).val / (a i).val
            rw [hn, mul_div_cancel_right]
          · change b * α j b = (a j).val / α i (a j).val
            calc
              _ = (b⁻¹ * (α j b)⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv, inv_inv, mul_comm]
              _ = (a j).val / ((b⁻¹ * (α j b)⁻¹) * (a j).val) := by
                rw [div_eq_mul_inv, mul_inv_rev (b⁻¹ * (α j b)⁻¹) (a j).val,
                  ← mul_assoc, mul_inv_cancel, one_mul]
              _ = _ := by rw [← hn']
        )
        _ = _ := by
          simp only [Nat.card_coe_set_eq, Set.ncard_singleton, Finset.prod_const_one, one_mul]
    apply hF'.trans
    refine Finset.prod_le_prod fun p _ => (card_abelian_norm_fibre_le (f p) (v p)).trans_eq ?_
    apply Nat.card_congr
    exact
      { toFun := fun b => ⟨b.val, by
          have h := MonoidHom.mem_ker.mp b.property
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
        invFun := fun b => ⟨b.val, MonoidHom.mem_ker.mpr (Prod.ext b.property.1 b.property.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  calc
    _ ≤ ∑ a : SQ, gWith (F a) n := hcover
    _ ≤ ∑ _a : SQ, ∏ p : ElementarySwapPosition ι, Nat.card (C p) :=
      Finset.sum_le_sum fun a _ => hF a
    _ = _ := by
      have hSQ : Nat.card SQ = ∏ i : ι, Nat.card (A i) := Nat.card_pi
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card,
        hSQ, Nat.cast_id, C]

end Erdos1160

/--
info: 'Erdos1160.gWith_abelian_norm_chart_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_norm_chart_le
