module

public import Erdos1160.InnerAutomorphismQuotient
public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.ElementaryExtensionCenterBound
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RankSevenFrattiniAction

/-!
# Rank-five extensions with nonabelian Frattini subgroup

An elementary outer action of order at most eight can use the first three
binary quotient coordinates. Choosing representatives for the involutive
outer classes fixes the marked action, leaving central square and swap data.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

/-- Rank five with a nonabelian Frattini subgroup. -/
def RankFiveNonabelianFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ ¬ IsMulCommutative (frattini P)

private abbrev BinaryFive := Multiplicative (Fin 5 → ZMod 2)

private abbrev innerRange (N : Type*) [Group N] :=
  (MulAut.conj : N →* MulAut N).range

private def binaryFiveVector (i : Fin 5) : BinaryFive :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem binaryFive_square (q : BinaryFive) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem extension_conjAct_inl {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (a : N) : S.conjAct (S.inl a) = MulAut.conj a := by
  ext b
  apply S.inl_injective
  rw [S.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]

private theorem exists_extension_outer_action {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) :
    ∃ φ : Q →* (MulAut N ⧸ innerRange N), ∀ x,
      φ (S.rightHom x) = QuotientGroup.mk' (innerRange N) (S.conjAct x) := by
  let π := QuotientGroup.mk' (innerRange N)
  let f := π.comp S.conjAct
  have hker : S.rightHom.ker ≤ f.ker := by
    intro x hx
    rw [← S.range_inl_eq_ker_rightHom] at hx
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
    apply MonoidHom.mem_ker.mpr
    change π (S.conjAct (S.inl a)) = 1
    rw [extension_conjAct_inl]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective S.rightHom S.rightHom_surjective
  let F := QuotientGroup.lift S.rightHom.ker f hker
  refine ⟨F.comp e.symm.toMonoidHom, fun x => ?_⟩
  change F (e.symm (e (QuotientGroup.mk' S.rightHom.ker x))) = f x
  rw [e.symm_apply_apply]
  rfl

private theorem exists_lift_with_outer_action {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (x : E) (α : MulAut N)
    (hα : QuotientGroup.mk' (innerRange N) α = QuotientGroup.mk' (innerRange N) (S.conjAct x)) :
    ∃ y : E, S.rightHom y = S.rightHom x ∧ S.conjAct y = α := by
  have hker : α * (S.conjAct x)⁻¹ ∈ innerRange N :=
    QuotientGroup.eq_iff_div_mem.mp hα
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hker
  have hinl : S.rightHom (S.inl a) = 1 :=
    MonoidHom.mem_ker.mp (S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩)
  refine ⟨S.inl a * x, by rw [map_mul, hinl, one_mul], ?_⟩
  rw [map_mul, extension_conjAct_inl, ha, inv_mul_cancel_right]

private def markedAction {N : Type} [Group N] {k : ℕ} (α : Fin k → MulAut N)
    (c : Fin 3 → Fin k) (i : Fin 5) : MulAut N :=
  if hi : i.val < 3 then α (c ⟨i.val, hi⟩) else 1

private theorem exists_rank_five_lifts {N E : Type} [Group N] [Finite N] [Group E]
    {k : ℕ} (α : Fin k → MulAut N)
    (hα : ∀ a : MulAut N, a ^ 2 ∈ innerRange N → ∃ i, α i * a⁻¹ ∈ innerRange N)
    (hsmall : ∀ H : Subgroup (MulAut N ⧸ innerRange N),
      (∀ a : H, a ^ 2 = 1) → Nat.card H ≤ 8)
    (S : GroupExtension N E BinaryFive) :
    ∃ (c : Fin 3 → Fin k) (T : GroupExtension N E BinaryFive) (x : Fin 5 → E),
      (∀ i, T.rightHom (x i) = binaryFiveVector i) ∧
      ∀ i, T.conjAct (x i) = markedAction α c i := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let π := QuotientGroup.mk' (innerRange N)
  obtain ⟨φ, hφ⟩ := exists_extension_outer_action S
  have hsq (a : φ.range) : a ^ 2 = 1 := by
    obtain ⟨q, rfl⟩ := φ.rangeRestrict_surjective a
    rw [← map_pow, binaryFive_square, map_one]
  obtain ⟨r, ⟨q⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq
  have hr : Nat.card φ.range = 2 ^ r := by
    rw [Nat.card_congr q.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
      Nat.card_fin, Nat.card_zmod]
  have hr₃ : r ≤ 3 :=
    (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hr ▸ hsmall φ.range hsq)
  obtain ⟨hr₅, e, he⟩ := exists_binary_action_coordinates φ q
  have hpassive (i : Fin 5) (hi : 3 ≤ i.val) : φ (e (binaryFiveVector i)) = 1 := by
    have hk : q (φ.rangeRestrict (e (binaryFiveVector i))) = 1 := by
      apply Multiplicative.toAdd.injective
      funext j
      change (q (φ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single i 1))))).toAdd j = 0
      rw [he]
      apply Pi.single_eq_of_ne
      intro hj
      have hval := congrArg Fin.val hj
      change j.val = i.val at hval
      omega
    exact congrArg Subtype.val (q.injective (hk.trans (map_one q).symm))
  choose y hy using fun i => S.rightHom_surjective (e (binaryFiveVector i))
  have hysq (i : Fin 5) : S.conjAct (y i) ^ 2 ∈ innerRange N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (S.conjAct (y i) ^ 2) = 1
    rw [map_pow, ← hφ, ← map_pow, binaryFive_square, map_one]
  let j : Fin 3 → Fin 5 := Fin.castLE (by decide)
  choose c hc using fun i : Fin 3 => hα _ (hysq (j i))
  have hmark (i : Fin 5) : π (markedAction α c i) = π (S.conjAct (y i)) := by
    by_cases hi : i.val < 3
    · rw [markedAction, dite_eq_left hi]
      apply QuotientGroup.eq_iff_div_mem.mpr
      exact hc ⟨i.val, hi⟩
    · rw [markedAction, dite_eq_right hi, map_one, ← hφ, hy, hpassive i (by omega)]
  choose x hx hact using fun i => exists_lift_with_outer_action S (y i) _ (hmark i)
  let T := remarkExtensionQuotient S e.symm
  refine ⟨c, T, x, fun i => ?_, fun i => ?_⟩
  · change e.symm (S.rightHom (x i)) = binaryFiveVector i
    rw [hx, hy, e.symm_apply_apply]
  · rw [remarkExtensionQuotient_conjAct]
    exact hact i

private def MarkedRankFiveExtension {N : Type} [Group N] (a : Fin 5 → MulAut N)
    (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P BinaryFive) (x : Fin 5 → P),
    (∀ i, S.rightHom (x i) = binaryFiveVector i) ∧ ∀ i, S.conjAct (x i) = a i

private theorem marked_rank_five_extension_classes_le {N : Type} [Group N] [Finite N]
    (a : Fin 5 → MulAut N) :
    gWith (MarkedRankFiveExtension a) 512 ≤ Nat.card (center N) ^ 15 := by
  have h := gWith_elementary_extension_chart_center_le (MarkedRankFiveExtension a) 512 a (by
    rintro P _ ⟨S, x, hx, hact⟩
    exact ⟨S, x, elementaryExtensionWord_bijective_of_binary_lifts S x hx, hact,
      fun i => binaryFive_square (S.rightHom (x i)), fun _ _ => mul_comm _ _⟩)
  rw [Fintype.card_fin, show Fintype.card (ElementarySwapPosition (Fin 5)) = 10 by decide +kernel] at h
  exact h

/-- Involutive outer representatives and an order-eight bound on elementary
outer subgroups bound the binary rank-five extensions of a fixed kernel. -/
theorem binary_five_extension_classes_le_of_involutive_outer_cover {N : Type} [Group N] [Finite N]
    {k : ℕ} (α : Fin k → MulAut N)
    (hα : ∀ a : MulAut N, a ^ 2 ∈ (MulAut.conj : N →* MulAut N).range →
      ∃ i, α i * a⁻¹ ∈ (MulAut.conj : N →* MulAut N).range)
    (hsmall : ∀ H : Subgroup (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range),
      (∀ a : H, a ^ 2 = 1) → Nat.card H ≤ 8) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))) 512 ≤
      k ^ 3 * Nat.card (center N) ^ 15 := by
  have h := Higman.gWith_le_sum_of_order_cover
    (fun c : Fin 3 → Fin k => MarkedRankFiveExtension (markedAction α c))
    (P := fun P => Nonempty (GroupExtension N P BinaryFive)) (n := 512) (by
      rintro P _ ⟨S⟩
      obtain ⟨c, T, x, hx, hact⟩ := exists_rank_five_lifts α hα hsmall S
      exact ⟨c, T, x, hx, hact⟩)
  calc
    _ ≤ ∑ c : Fin 3 → Fin k, gWith (MarkedRankFiveExtension (markedAction α c)) 512 := h
    _ ≤ ∑ _ : Fin 3 → Fin k, Nat.card (center N) ^ 15 :=
      Finset.sum_le_sum fun c _ => marked_rank_five_extension_classes_le (markedAction α c)
    _ = _ := by simp

/-- Fixed model budgets for nonabelian Frattini kernels at order 512. -/
theorem order512_rank_five_nonabelian_frattini_classes_le_of_models
    (k z : OrderSixteenRepIndex → ℕ)
    (hmodel : ∀ j : OrderSixteenRepIndex, ¬ IsMulCommutative (OrderSixteenMarkedRep j.1) →
      let N := OrderSixteenMarkedRep j.1
      Nat.card (center N) ≤ z j ∧
        (∃ α : Fin (k j) → MulAut N, ∀ a : MulAut N,
          a ^ 2 ∈ (MulAut.conj : N →* MulAut N).range →
          ∃ i, α i * a⁻¹ ∈ (MulAut.conj : N →* MulAut N).range) ∧
        ∀ H : Subgroup (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range),
          (∀ a : H, a ^ 2 = 1) → Nat.card H ≤ 8) :
    gWith RankFiveNonabelianFrattini 512 ≤ ∑ j : OrderSixteenRepIndex, (k j) ^ 3 * (z j) ^ 15 := by
  let F (j : OrderSixteenRepIndex) (P : FiniteGrp.{0}) : Prop :=
    ¬ IsMulCommutative (OrderSixteenMarkedRep j.1) ∧
      Nonempty (GroupExtension (OrderSixteenMarkedRep j.1) P BinaryFive)
  have hcount (j : OrderSixteenRepIndex) : gWith (F j) 512 ≤ (k j) ^ 3 * (z j) ^ 15 := by
    by_cases hj : IsMulCommutative (OrderSixteenMarkedRep j.1)
    · have hf : classesWith (F j) 512 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨P, ⟨_, hP⟩, _⟩
        exact hP.1 hj
      change (classesWith (F j) 512).ncard ≤ _
      rw [hf, Set.ncard_empty]
      exact Nat.zero_le _
    · obtain ⟨hZ, ⟨α, hα⟩, hsmall⟩ := hmodel j hj
      have hm := Higman.gWith_le_of_order_cover (P := F j)
        (Q := fun P => Nonempty (GroupExtension (OrderSixteenMarkedRep j.1) P BinaryFive))
        (n := 512) (fun _ _ hP => hP.2)
      exact hm.trans ((binary_five_extension_classes_le_of_involutive_outer_cover α hα hsmall).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZ _)))
  have hcover : ∀ P : FiniteGrp.{0}, Nat.card P = 512 → RankFiveNonabelianFrattini P →
      ∃ j, F j P := by
    rintro P hP ⟨hr, hnc⟩
    have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
    have hN : Nat.card (frattini P) = 16 := by
      have h := (frattini P).card_mul_index
      rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
      omega
    obtain ⟨e⟩ := frattini_binary_coordinates hp
    let e' : (P ⧸ frattini P) ≃* BinaryFive := by
      change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
      rw [← hr]
      exact e
    obtain ⟨j, ⟨u⟩⟩ := order_sixteen_models (frattini P) hN
    refine ⟨j, fun h => hnc ⟨⟨fun a b => u.injective ?_⟩⟩,
      ⟨changeKernel u.symm (extensionOfQuotient (frattini P) e')⟩⟩
    rw [map_mul, map_mul, h.is_comm.comm]
  exact (Higman.gWith_le_sum_of_order_cover F hcover).trans (Finset.sum_le_sum fun j _ => hcount j)

/-- Rank five allows at most five cyclic complement actions per Sylow two kernel. -/
theorem normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le_five_mul :
    gWith (HasNormalSylowTwoKernel RankFiveNonabelianFrattini) 1536 ≤
      5 * gWith RankFiveNonabelianFrattini 512 := by
  apply normal_sylow_two_kernel_classes_le_of_frattini RankFiveNonabelianFrattini 9 5
  intro P _ hP
  rw [hP.1, Higman.factorization_glCard_three]
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_nonabelian_frattini_classes_le_of_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_nonabelian_frattini_classes_le_of_models

/-- info: 'Erdos1160.normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le_five_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le_five_mul
