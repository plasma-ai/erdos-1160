module

public import Erdos1160.CommutingPlaneActions
public import Erdos1160.Order21600Centralizers
public import Erdos1160.SmallDegreeExclusions

/-!
# Excluding simple groups of order 21600

The fixed point count requires twelve shared elements. The normalizer
acts through a group of order four. Its automorphisms commute, so the
shared elements are covered by two subgroups of order five.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative
open Erdos1160.SeedFourteen

namespace Erdos1160.Order21600

private theorem commuting {G : Type} [Group G] [Finite G] (P : Sylow 5 G)
    (hP : Nat.card P = 25) (hn : Nat.card (normalizer (P : Set G)) = 100) :
    ∀ a ∈ P.toSubgroup.normalizerMonoidHom.range,
      ∀ b ∈ P.toSubgroup.normalizerMonoidHom.range, Commute a b := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hP
  let N := normalizer (P : Set G)
  let K := P.toSubgroup.subgroupOf N
  let : K.Normal := (normal_subgroupOf_iff_le_normalizer le_normalizer).mpr le_rfl
  have hk : Nat.card K = 25 :=
    (Nat.card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv).trans hP
  have hq : Nat.card (N ⧸ K) = 4 := by
    have h := K.card_mul_index
    rw [hk, K.index_eq_card, hn] at h
    omega
  let : IsMulCommutative (N ⧸ K) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hq
  have hle : K ≤ P.toSubgroup.normalizerMonoidHom.ker := by
    rw [normalizerMonoidHom_ker]
    exact fun _ h => P.le_centralizer h
  let f := QuotientGroup.lift K P.toSubgroup.normalizerMonoidHom hle
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact (show Commute (QuotientGroup.mk' K u) (QuotientGroup.mk' K v) from mul_comm _ _).map f

theorem simple_21600_eq_zero : gWith (fun G => IsSimpleGroup G) 21600 = 0 := by
  apply SeedFifteen.simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have size (S : Sylow 5 G) : Nat.card S = 25 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 864) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (size P)
  have he := shared_five_count_constraints size P (fun Q hq hl => (pair_data hG hns P Q hq hl).1)
  dsimp only at he
  rw [five_card hG hns] at he
  have hlo : Nat.card (SharedFiveElements P) = 12 := by omega
  have hup := card_le_of_commuting_plane_actions (size P) (SharedFiveElements P)
    (fun _ h => h.1) _ (commuting P (size P) (normalizer_card hG hns P))
    (shared_stabilizer hG hns P)
  omega

end Erdos1160.Order21600

/-- info: 'Erdos1160.Order21600.simple_21600_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order21600.simple_21600_eq_zero
