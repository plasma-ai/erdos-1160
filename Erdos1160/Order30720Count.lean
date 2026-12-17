module

public import Erdos1160.Order30720MixedCoreCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalAbelianHallCount
import Erdos1160.NormalPrime
import Erdos1160.Order1024RankNineCentralCount
import Erdos1160.Order6144PositiveQuotientCount
import Erdos1160.Order10240Count
import Erdos1160.OddFifteenActionCover
import Erdos1160.PrimeSquareAndFifteen
import Mathlib.Data.Fin.VecNotation

/-!
# Solvable groups of order 30720

A normal Sylow subgroup gives a coprime extension. The other solvable groups
have binary cores of orders 1024, 512, and 256.
-/

@[expose] public section

namespace Erdos1160

local instance order30720CountPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order30720CountPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Count semidirect products by conjugating the actions of the cyclic complement. -/
theorem OddFifteen.normal_two_le {a : ℕ} (ha : a ≤ 14) :
    gWith HasNormalSylowTwo (2 ^ a * 15) ≤ g (2 ^ a) * OddFifteen.actionBound a := by
  have hcover : classesWith HasNormalSylowTwo (2 ^ a * 15) ⊆
      classesWith (HasNormalSubgroupWith (fun _ => True) (2 ^ a)) (2 ^ a * 15) := by
    rintro _ ⟨G, ⟨hG, P, hP⟩, rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := a) (k := 15) hG (by decide)).1
    exact ⟨G, ⟨hG, P.toSubgroup, hP, trivial, hcard⟩, rfl⟩
  have hfixed (N P : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ a) (_ : True)
      (hP : Nat.card P = 15) :
      gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) (2 ^ a * 15) ≤
        OddFifteen.actionBound a := by
    obtain ⟨A, hA, hrep⟩ := OddFifteen.action_cover hN ha hP
    let I := {f : P →* MulAut N // A f.range}
    let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
      DFunLike.coe_injective
    let : Finite (P →* MulAut N) := Finite.of_injective (fun f : P →* MulAut N =>
      (f : P → MulAut N)) DFunLike.coe_injective
    apply gWith_fixed_semidirect_le_of_representatives N P (2 ^ a * 15)
      (OddFifteen.actionBound a) (fun i : I => i.val) hA
    intro f
    obtain ⟨u, hu⟩ := hrep f
    refine ⟨⟨(MulAut.conj u).toMonoidHom.comp f, hu⟩, ⟨?_⟩⟩
    exact SemidirectProduct.congr' (φ₁ := f) u (MulEquiv.refl P)
  have hcount := normal_hall_classes_le_of_action_class_bound (fun _ => True)
    (b := 2 ^ a) (c := 15) (B := OddFifteen.actionBound a) (Nat.two_pow_pos a)
    ((by decide : Nat.Coprime 2 15).pow_left a) hfixed
  have hx : gWith (HasNormalSubgroupWith (fun _ => True) (2 ^ a)) (2 ^ a * 15) ≤
      g (2 ^ a) * OddFifteen.actionBound a := by
    rw [g_fifteen, one_mul] at hcount
    calc
      _ ≤ gWith (fun _ => True) (2 ^ a) * OddFifteen.actionBound a := hcount
      _ = _ := by simp only [gWith, g, and_true]
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans hx

/-- A normal binary Sylow subgroup has at most 34359738368 actions per kernel class. -/
theorem gWith_order30720_normal_two_le :
    gWith HasNormalSylowTwo 30720 ≤ 73244428765066820135895540632326766592 := by
  exact (OddFifteen.normal_two_le (a := 11) (by decide)).trans
    ((Nat.mul_le_mul_right _ order2048_classes_le_of_order6144).trans (by decide))

/-- The normal Sylow counts and the three mixed core counts bound the solvable classes. -/
theorem gWith_order30720_solvable_le :
    gWith (fun G => Group.IsSolvable G) 30720 ≤ 61196657515844388291980329874178613182464 := by
  classical
  let F : Fin 6 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 3, HasNormalPrime 5, HasNormalSylowTwo,
      Order30720MixedCore 1, Order30720MixedCore 2, Order30720MixedCore 3]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := fun G => Group.IsSolvable G) F (n := 30720) (by
    intro G hG hs
    by_cases h3 : HasNormalPrime 3 G
    · exact ⟨0, h3⟩
    by_cases h5 : HasNormalPrime 5 G
    · exact ⟨1, h5⟩
    by_cases h2 : HasNormalSylowTwo G
    · exact ⟨2, h2⟩
    obtain ⟨b, h1, h3', hb⟩ := order30720_mixed_core_cover G hG hs h3 h5 h2
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl
    · exact ⟨3, hb⟩
    · exact ⟨4, hb⟩
    · exact ⟨5, hb⟩)
  have h3 : gWith (HasNormalPrime 3) 30720 ≤ 104254302850793577675997616428757811200 :=
    (normal_prime_classes_le 3 10240 (by decide)).trans (Nat.mul_le_mul_left 10240 order10240_le)
  have h5 : gWith (HasNormalPrime 5) 30720 ≤ 26194248949909265089951350915072 :=
    (normal_prime_classes_le 5 6144 (by decide)).trans (Nat.mul_le_mul_left 6144 order6144_positive_quotient_count_le)
  refine hcover.trans ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact Nat.add_le_add h3 (Nat.add_le_add h5 (Nat.add_le_add gWith_order30720_normal_two_le
    (Nat.add_le_add gWith_order30720_mixed_core_one_le
      (Nat.add_le_add gWith_order30720_mixed_core_two_le gWith_order30720_mixed_core_three_le))))

end Erdos1160

/-- info: 'Erdos1160.gWith_order30720_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order30720_solvable_le
