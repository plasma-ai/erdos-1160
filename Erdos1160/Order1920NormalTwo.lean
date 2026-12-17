module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.FifteenSmallActionCover
import Erdos1160.NormalAbelianHallCount
import Erdos1160.SylowCore
import Erdos1160.PrimeSquareAndFifteen

/-!
# The normal Sylow two count at order 1920
-/

@[expose] public section

namespace Erdos1160

/-- At most 66,374,640 groups of order 1920 have a normal Sylow two subgroup. -/
theorem gWith_order1920_normal_two_le : gWith HasNormalSylowTwo 1920 ≤ 66374640 := by
  have hcover : classesWith HasNormalSylowTwo 1920 ⊆
      classesWith (HasNormalSubgroupWith (fun _ => True) 128) 1920 := by
    rintro _ ⟨G, ⟨hG, P, hP⟩, rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 7) (k := 15) hG (by decide)).1
    exact ⟨G, ⟨hG, P.toSubgroup, hP, trivial, hcard⟩, rfl⟩
  have hfixed (N P : FiniteGrp.{0}) (hN : Nat.card N = 128) (_ : True)
      (hP : Nat.card P = 15) :
      gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) 1920 ≤ 405 := by
    obtain ⟨A, hA, hrep⟩ :=
      exists_small_odd_fifteen_action_range_predicate (n := 7) hN (by decide) hP
    let : Finite (MulAut N) :=
      Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
    let : Finite (P →* MulAut N) :=
      Finite.of_injective (fun f : P →* MulAut N => (f : P → MulAut N)) DFunLike.coe_injective
    apply gWith_fixed_semidirect_le_of_representatives N P 1920 405
      (fun f : {f : P →* MulAut N // A f.range} => f.val) hA
    intro φ
    obtain ⟨e, he⟩ := hrep φ
    exact ⟨⟨_, he⟩, ⟨SemidirectProduct.congr' e (MulEquiv.refl P)⟩⟩
  have hcount := normal_hall_classes_le_of_action_class_bound (fun _ => True)
    (b := 128) (c := 15) (B := 405) (by decide) (by decide) hfixed
  have hx : gWith (HasNormalSubgroupWith (fun _ => True) 128) 1920 ≤ g 128 * 405 := by
    rw [g_fifteen, one_mul] at hcount
    calc
      _ ≤ gWith (fun _ => True) 128 * 405 := hcount
      _ = _ := by simp only [gWith, g, and_true]
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hx.trans (Nat.mul_le_mul_right 405 g_one_hundred_twenty_eight_le))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1920_normal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1920_normal_two_le
