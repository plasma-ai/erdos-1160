module

public import Erdos1160.PrimeLineCentralizer
public import Erdos1160.PrimeLineDistance
public import Erdos1160.PrimeSquareDegree
import all Erdos1160.Order7200LineFlags

/-!
# A permutation degree bound from paths of length two

Without a faithful action of degree at most `d`, the common centralizer
bound gives uniqueness of the middle vertex on a shortest path of
length two. The resulting count strengthens the usual incidence bound.
-/

@[expose] public section

open Subgroup Equiv Erdos1160.SeedThirteen Erdos1160.SeedFourteen
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160

def DistanceTest (n p m d : ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors m, LineTestAt n p m d r fun i b k =>
    b * (k - 1) * (b * (k - 1) + 1 - k) + (b * (k - 1) + 1) ≤ i → i ≤ d

instance (n p m d : ℕ) : Decidable (DistanceTest n p m d) := by
  unfold DistanceTest
  infer_instance

theorem embedding_of_distance_test {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] {n p m d : ℕ} (hp : p.Prime) (hG : Nat.card G = n) (hn : n = p ^ 2 * m)
    (hm : ¬ p ∣ m) (hm₁ : 1 < m) (hs : n ≤ (p * (p + 1)) ^ 2 * d) (h : DistanceTest n p m d) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  let : Fact p.Prime := ⟨hp⟩
  have hP (P : Sylow p G) := sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm
  let U : Sylow p G := default
  have hr : Nat.card (Sylow p G) ∈ socleFactoredDivisors m := by
    rw [socleFactoredDivisors_eq]
    exact Nat.mem_divisors.mpr ⟨(hP U).2 ▸ U.card_dvd_index, by omega⟩
  by_contra hact
  obtain ⟨P, Q, _, hR, hgt, k, hflags, hbound⟩ :=
    shared_pair_of_no_embedding hp hG hn hm hm₁ hact (h _ hr)
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hd : Nat.card (Lines R) = H.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [card_lines_mul_normalizer, Nat.mul_comm H.index, H.card_mul_index]
  have hcube : ¬ p ^ 3 ∣ Nat.card G := by
    rw [hG, hn, pow_succ p 2]
    exact fun h => hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h)
  apply hgt.not_ge
  apply hbound
  exact PrimeSquareLineGraph.distance_two_of_unique
    (SharedLine.common_centralizer (hG.trans_le hs) hcube hact) (fun T => (hP T).1)
    hR P (show R ≤ P.toSubgroup from inf_le_left) hd (r := Nat.card (Sylow p H)) rfl hflags

end Erdos1160

/-- info: 'Erdos1160.embedding_of_distance_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.embedding_of_distance_test
