module

public import Erdos1160.FixedSocleOuterCount
public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.OddKernelLifts

import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.OddHolomorphCensus
import all Erdos1160.OrderTwoHundredSixteenNormalTwo
import all Erdos1160.PrimeIndexExtensionCount
import all Erdos1160.RankFiveNonabelianFrattiniCount

/-!
# Extensions with kernel of odd center

The quotient by the center of the kernel is a pullback determined by the outer
action. Counting its odd lifts avoids the cost of allowing arbitrary binary
extensions of a large quotient.
-/

@[expose] public section

namespace Erdos1160

private def outerPullback {N D : Type} [Group N] [Group D]
    (φ : D →* OuterAutomorphismGroup N) : Subgroup (D × MulAut N) where
  carrier := {x | φ x.1 = outerAutomorphismProjection N x.2}
  one_mem' := (map_one φ).trans (map_one _).symm
  mul_mem' {x y} hx hy :=
    (map_mul φ x.1 y.1).trans ((congrArg₂ (· * ·) hx hy).trans
      (map_mul (outerAutomorphismProjection N) x.2 y.2).symm)
  inv_mem' {x} hx :=
    (map_inv φ x.1).trans ((congrArg Inv.inv hx).trans
      (map_inv (outerAutomorphismProjection N) x.2).symm)

private def IsOuterPullback (N D : Type) [Group N] [Group D] (G : FiniteGrp.{0}) : Prop :=
  ∃ φ : D →* OuterAutomorphismGroup N, Nonempty (G ≃* outerPullback φ)

private theorem odd_kernel_over_outer_pullback {N D : Type} [Group N] [Group D]
    [Finite N] [Finite D] (ho : Odd (Nat.card (Subgroup.center N)))
    (E : FiniteGrp.{0}) (S : GroupExtension N E D) :
    HasOddKernelOver (IsOuterPullback N D) E := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  obtain ⟨φ, hφ⟩ := exists_extension_outer_action S
  let f : E →* outerPullback φ :=
    (S.rightHom.prod S.conjAct).codRestrict (outerPullback φ) (fun x => hφ x)
  refine ⟨FiniteGrp.of (outerPullback φ), ⟨φ, ⟨MulEquiv.refl _⟩⟩, f, ?_, ?_⟩
  · rintro ⟨⟨d, a⟩, ha⟩
    obtain ⟨x, rfl⟩ := S.rightHom_surjective d
    obtain ⟨y, hy, hya⟩ := exists_lift_with_outer_action S x a (ha.symm.trans (hφ x))
    exact ⟨y, Subtype.ext (Prod.ext hy hya)⟩
  have hk : f.ker ≤ (Subgroup.center N).map S.inl := by
    intro x hx
    have h := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    change (S.rightHom x, S.conjAct x) = (1, 1) at h
    have hx : x ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom]
      exact MonoidHom.mem_ker.mpr (congrArg Prod.fst h)
    obtain ⟨a, rfl⟩ := hx
    refine ⟨a, ?_, rfl⟩
    rw [← ker_conj_eq_center N]
    apply MonoidHom.mem_ker.mpr
    rw [← extension_conjAct_inl S]
    exact congrArg Prod.snd h
  exact ho.of_dvd_nat ((Subgroup.card_dvd_of_le hk).trans (Subgroup.card_map_dvd _ _))

private theorem rank_le_of_card_le_two_pow (G : Type) [Group G] [Finite G]
    {s : ℕ} (hs : Nat.card G ≤ 2 ^ s) : Group.rank G ≤ s := by
  refine ((rank_le_prime_factor_length G).trans (factors_le_log_bits Nat.card_pos)).trans ?_
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le Nat.card_pos.ne').trans hs)

private theorem outer_pullback_count (N D : Type) [Group N] [Group D] [Finite N] [Finite D]
    {s m : ℕ} (hN : Nat.card N ≤ 2 ^ s) (hD : Nat.card D ≤ 2 ^ m) (k : ℕ) :
    gWith (IsOuterPullback N D) k ≤ 2 ^ (s ^ 2 * m) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (D →* OuterAutomorphismGroup N) := Finite.of_injective
    (fun f : D →* OuterAutomorphismGroup N => (f : D → OuterAutomorphismGroup N))
    DFunLike.coe_injective
  let model (φ : D →* OuterAutomorphismGroup N) := cls (FiniteGrp.of (outerPullback φ))
  have hcover : classesWith (IsOuterPullback N D) k ⊆ Set.range model := by
    rintro _ ⟨G, ⟨_, φ, ⟨e⟩⟩, rfl⟩
    exact ⟨φ, ((cls_eq_iff G _).mpr ⟨e⟩).symm⟩
  have houter : Nat.card (OuterAutomorphismGroup N) ≤ 2 ^ s ^ 2 := by
    rw [sq, pow_mul]
    exact (Nat.card_le_card_of_surjective (outerAutomorphismProjection N)
      (QuotientGroup.mk'_surjective _)).trans ((card_mulAut_le_card_pow_rank N).trans
        ((Nat.pow_le_pow_left hN _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _)
          (rank_le_of_card_le_two_pow N hN))))
  rw [pow_mul]
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (D →* OuterAutomorphismGroup N) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ _ := card_hom_le_card_pow_rank.trans ((Nat.pow_le_pow_left houter _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (rank_le_of_card_le_two_pow D hD)))

/-- The outer action and the possible odd lifts bound the extension count. -/
theorem gWith_extension_le_of_odd_center (N D : Type) [Group N] [Group D] [Finite N]
    [Finite D] (ho : Odd (Nat.card (Subgroup.center N))) {s m t n : ℕ}
    (hN : Nat.card N ≤ 2 ^ s) (hD : Nat.card D ≤ 2 ^ m)
    (hn : 0 < n) (hm : n ≤ 2 ^ m) (ht : oddPart n ≤ 2 ^ t) :
    gWith (fun E => Nonempty (GroupExtension N E D)) n ≤
      2 ^ (s ^ 2 * m + (2 * m + t * (t + 1) ^ 2 + 1) * t) := by
  rw [pow_add]
  refine (Higman.gWith_le_of_order_cover ?_).trans
    (gWith_odd_kernel_le (IsOuterPullback N D) ?_ (fun k _ _ _ =>
      outer_pullback_count N D hN hD k) hn hm ht)
  · rintro E _ ⟨S⟩
    exact odd_kernel_over_outer_pullback ho E S
  · rintro E F e ⟨φ, ⟨f⟩⟩
    exact ⟨φ, ⟨e.trans f⟩⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_le_of_odd_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_odd_center
