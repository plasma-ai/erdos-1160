module

public import Erdos1160.Order7680MixedCoreCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalAbelianHallCount
import Erdos1160.NormalPrime
import Erdos1160.Order1536Count
import all Erdos1160.Order2560Count
import Erdos1160.PrimeSquareAndFifteen
import Mathlib.Data.Fin.VecNotation

/-!
# Solvable groups of order 7680

A normal Sylow subgroup gives a coprime extension. The other solvable groups
have binary cores of orders 256, 128, and 64.
-/

@[expose] public section

namespace Erdos1160

local instance order7680CountPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order7680CountPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- A normal binary Sylow subgroup has at most 6075 actions per kernel class. -/
theorem gWith_order7680_normal_two_le : gWith HasNormalSylowTwo 7680 ≤ 1709960483517235200 := by
  have hcover : classesWith HasNormalSylowTwo 7680 ⊆
      classesWith (HasNormalSubgroupWith (fun _ => True) 512) 7680 := by
    rintro _ ⟨G, ⟨hG, P, hP⟩, rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 9) (k := 15) hG (by decide)).1
    exact ⟨G, ⟨hG, P.toSubgroup, hP, trivial, hcard⟩, rfl⟩
  have hfixed (N P : FiniteGrp.{0}) (hN : Nat.card N = 512) (_ : True)
      (hP : Nat.card P = 15) :
      gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) 7680 ≤ 6075 := by
    obtain ⟨A, hA, hrep⟩ :=
      exists_odd_fifteen_action_range_predicate_le_6075 (n := 9) hN (by decide) hP
    let I := {f : P →* MulAut N // A f.range}
    let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
      DFunLike.coe_injective
    let : Finite (P →* MulAut N) := Finite.of_injective (fun f : P →* MulAut N =>
      (f : P → MulAut N)) DFunLike.coe_injective
    apply gWith_fixed_semidirect_le_of_representatives N P 7680 6075 (fun i : I => i.val) hA
    intro f
    obtain ⟨u, hu⟩ := hrep f
    refine ⟨⟨(MulAut.conj u).toMonoidHom.comp f, hu⟩, ⟨?_⟩⟩
    exact SemidirectProduct.congr' (φ₁ := f) u (MulEquiv.refl P)
  have hcount := normal_hall_classes_le_of_action_class_bound (fun _ => True)
    (b := 512) (c := 15) (B := 6075) (by decide) (by decide) hfixed
  have hx : gWith (HasNormalSubgroupWith (fun _ => True) 512) 7680 ≤ g 512 * 6075 := by
    rw [g_fifteen, one_mul] at hcount
    calc
      _ ≤ gWith (fun _ => True) 512 * 6075 := hcount
      _ = _ := by simp only [gWith, g, and_true]
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hx.trans (Nat.mul_le_mul_right 6075 order512_le_two_pow48))

/-- The normal Sylow counts and the three mixed core counts bound the solvable classes. -/
theorem gWith_order7680_solvable_le :
    gWith (fun G => Group.IsSolvable G) 7680 ≤ 4541357581749242531151872 := by
  classical
  let F : Fin 6 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 3, HasNormalPrime 5, HasNormalSylowTwo,
      Order7680MixedCore 1, Order7680MixedCore 2, Order7680MixedCore 3]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := fun G => Group.IsSolvable G) F (n := 7680) (by
    intro G hG hs
    by_cases h3 : HasNormalPrime 3 G
    · exact ⟨0, h3⟩
    by_cases h5 : HasNormalPrime 5 G
    · exact ⟨1, h5⟩
    by_cases h2 : HasNormalSylowTwo G
    · exact ⟨2, h2⟩
    obtain ⟨b, h1, h3', hb⟩ := order7680_mixed_core_cover G hG hs h3 h5 h2
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl
    · exact ⟨3, hb⟩
    · exact ⟨4, hb⟩
    · exact ⟨5, hb⟩)
  have h3 : gWith (HasNormalPrime 3) 7680 ≤ 1162013356657674813440 :=
    (normal_prime_classes_le 3 2560 (by decide)).trans (Nat.mul_le_mul_left 2560 order2560_le)
  have h5 : gWith (HasNormalPrime 5) 7680 ≤ 864691128455135232 :=
    (normal_prime_classes_le 5 1536 (by decide)).trans (Nat.mul_le_mul_left 1536 order1536_le_two_pow49)
  refine hcover.trans ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact Nat.add_le_add h3 (Nat.add_le_add h5 (Nat.add_le_add gWith_order7680_normal_two_le
    (Nat.add_le_add gWith_order7680_mixed_core_one_le
      (Nat.add_le_add gWith_order7680_mixed_core_two_le gWith_order7680_mixed_core_three_le))))

end Erdos1160

/-- info: 'Erdos1160.gWith_order7680_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order7680_solvable_le
