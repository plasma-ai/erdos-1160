module

public import Erdos1160.FiveCommonCentralizer
public import Erdos1160.PrimeLineDistance
import all Erdos1160.Order7200LineFlags

/-!
# Counting conjugate subgroups at distance two

Join two conjugates of a subgroup of order five when a Sylow subgroup
contains both. Neighbors of a fixed vertex lead to disjoint sets of
vertices at distance two. Otherwise two noncommuting elements of order
five have two distinct common centralizing subgroups of order five.
-/

@[expose] public section

open MulAction Subgroup Finset
open scoped Pointwise
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.PrimeSquareLineGraph

attribute [local instance] subgroupConj
local instance distancePrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

private theorem common_line (hg : Nat.card G < 36000) (h11 : ¬ 11 ∣ Nat.card G)
    (h5 : 25 ∣ Nat.card G) (h125 : ¬ 125 ∣ Nat.card G)
    (X Z U V : Subgroup G) (hx : Nat.card X = 5) (hz : Nat.card Z = 5)
    (hu : Nat.card U = 5) (hv : Nat.card V = 5) (hn : ¬ X ≤ centralizer (Z : Set G))
    (hxu : X ≤ centralizer (U : Set G)) (hzu : Z ≤ centralizer (U : Set G))
    (hxv : X ≤ centralizer (V : Set G)) (hzv : Z ≤ centralizer (V : Set G)) : U = V :=
  common_line_of_unique (p := 5) (SharedFive.common_centralizer hg h11 h5 h125)
    X Z U V hx hz hu hv hn hxu hzu hxv hzv

theorem distance_two_bound {L : Subgroup G}
    (hg : Nat.card G < 36000) (h11 : ¬ 11 ∣ Nat.card G)
    (h5 : 25 ∣ Nat.card G) (h125 : ¬ 125 ∣ Nat.card G)
    (hG : ∀ Q : Sylow 5 G, Nat.card Q = 5 ^ 2) (hL : Nat.card L = 5)
    (P : Sylow 5 G) (hLP : L ≤ P.toSubgroup) {d r k : ℕ}
    (hd : Nat.card (Lines L) = d) (hr : Nat.card (Sylow 5 (normalizer (L : Set G))) = r)
    (hflags : d * r = Nat.card (Sylow 5 G) * k) :
    r * (k - 1) * (r * (k - 1) + 1 - k) + (r * (k - 1) + 1) ≤ d :=
  distance_two_of_unique (p := 5) (SharedFive.common_centralizer hg h11 h5 h125)
    hG hL P hLP hd hr hflags

end Erdos1160.PrimeSquareLineGraph
