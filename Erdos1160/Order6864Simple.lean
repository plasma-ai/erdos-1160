module

public import Erdos1160.Definitions
public import Erdos1160.Order1680PrimaryCount
import all Erdos1160.Order1680Simple
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SeedThirteenPrimeSocleDivisors

public section

open Subgroup

namespace Erdos1160.SeedThirteen

/-- Cancelling the Sylow count against the normalizer order leaves only
the normalizer action on the prime-order Sylow subgroup. -/
private theorem primary_count_of_normalizer_action {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] {p m : ℕ} [Fact p.Prime] (hns : ¬ Group.IsSolvable G)
    (hG : Nat.card G = p * m) (hpm : p.Coprime m) (P : Sylow p G) :
    ∃ a, a ∣ p - 1 ∧ a ∣ Nat.card (normalizer (P : Set G)) ∧
      m * (p - 1) ≤ a * ({x : G | p ∣ orderOf x} : Set G).ncard := by
  have hp : p.Prime := Fact.out
  have hP : Nat.card P = p := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := m) (by simpa only [pow_one] using hG) (hp.coprime_iff_not_dvd.mp hpm)).1
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
  have hd := Subgroup.card_dvd_of_le (Subgroup.le_centralizer (P : Subgroup G))
  rw [show Nat.card P.toSubgroup = p from hP] at hd
  obtain ⟨c, hc⟩ := hd
  have hC (Q : Sylow p G) : Nat.card (centralizer (Q : Set G)) = p * c :=
    (order1680_sylow_centralizer_card_eq Q P).trans hc
  let a := Nat.card P.toSubgroup.normalizerMonoidHom.range
  let r := Nat.card (Sylow p G)
  obtain ⟨he, ha, _⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  change Nat.card (centralizer (P : Set G)) * a = _ at he
  refine ⟨a, ha, he ▸ dvd_mul_left _ _, ?_⟩
  have hNr : Nat.card (normalizer (P : Set G)) * r = p * m := by
    rw [show r = (normalizer (P : Set G)).index from P.card_eq_index_normalizer,
      Subgroup.card_mul_index, hG]
  rw [← he, hC P] at hNr
  have hm : a * (r * c) = m :=
    Nat.eq_of_mul_eq_mul_left hp.pos ((by ac_rfl : p * (a * (r * c)) = p * c * a * r).trans hNr)
  have hcount := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf hG hpm hC
  rw [← hm]
  calc
    a * (r * c) * (p - 1) = a * (r * (p - 1) * c) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left a hcount

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem false_of_simple_order6864 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 6864) : False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hn : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    exact (by decide : 6864 ≠ 2) (((Nat.dvd_prime hp).mp (by decide : 2 ∣ 6864)).resolve_left (by decide)).symm
  have h11 (P : Sylow 11 G) := actual_incidence_conditions 5 (by decide : 2 < 6864) hG
    (by decide : 6864 = 11 * 624) (by decide) hn P
  have h13 (P : Sylow 13 G) := actual_incidence_conditions 5 (by decide : 2 < 6864) hG
    (by decide : 6864 = 13 * 528) (by decide) hn P
  have b11 : ∀ r ∈ socleFactoredDivisors 624, primeSylowIncidenceConditions 5 6864 11 r →
      r = 78 := by decide +kernel
  have b13 : ∀ r ∈ socleFactoredDivisors 528, primeSylowIncidenceConditions 5 6864 13 r →
      r = 66 := by decide +kernel
  rw [socleFactoredDivisors_eq] at b11 b13
  have n11 (P : Sylow 11 G) : Nat.card (normalizer (P : Set G)) = 88 := by
    rw [(h11 P).2.1, b11 _ (h11 P).2.2.1 (h11 P).2.2.2]
  have n13 (P : Sylow 13 G) : Nat.card (normalizer (P : Set G)) = 104 := by
    rw [(h13 P).2.1, b13 _ (h13 P).2.2.1 (h13 P).2.2.2]
  let A (p : ℕ) : Set G := {x | p ∣ orderOf x}
  have h3 : 2288 ≤ (A 3).ncard := by
    obtain ⟨a, ha, _, hb⟩ := primary_count_of_normalizer_action hn (m := 2288) hG
      (by decide) (default : Sylow 3 G)
    have h := hb.trans (Nat.mul_le_mul_right (A 3).ncard (Nat.le_of_dvd (by decide) ha))
    change 2288 * 2 ≤ 2 * (A 3).ncard at h
    omega
  have ha11 : 3120 ≤ (A 11).ncard := by
    obtain ⟨a, ha, hd, hb⟩ := primary_count_of_normalizer_action hn (m := 624) hG
      (by decide) (default : Sylow 11 G)
    rw [n11] at hd
    have hle : a ≤ 2 := Nat.le_of_dvd (by decide) (Nat.dvd_gcd ha hd)
    have h := hb.trans (Nat.mul_le_mul_right (A 11).ncard hle)
    change 624 * 10 ≤ 2 * (A 11).ncard at h
    omega
  have ha13 : 1584 ≤ (A 13).ncard := by
    obtain ⟨a, ha, hd, hb⟩ := primary_count_of_normalizer_action hn (m := 528) hG
      (by decide) (default : Sylow 13 G)
    rw [n13] at hd
    have hle : a ≤ 4 := Nat.le_of_dvd (by decide) (Nat.dvd_gcd ha hd)
    have h := hb.trans (Nat.mul_le_mul_right (A 13).ncard hle)
    change 528 * 12 ≤ 4 * (A 13).ncard at h
    omega
  have dis {p q k : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p)
      (hN : ∀ P : Sylow p G, Nat.card (normalizer (P : Set G)) = k) (hq : ¬ q ∣ k) :
      Disjoint (A q) (A p) := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨P, h⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hP hy hx
    exact hq (hN P ▸ h.trans (Subgroup.card_dvd_of_le (Subgroup.centralizer_le_normalizer _)))
  have d1 : Disjoint (A 3) (A 11) := dis (fun P => (h11 P).1) n11 (by decide)
  have d2 : Disjoint (A 3 ∪ A 11) (A 13) := disjoint_sup_left.mpr
    ⟨dis (fun P => (h13 P).1) n13 (by decide), dis (fun P => (h13 P).1) n13 (by decide)⟩
  have hs := Set.ncard_le_card ((A 3 ∪ A 11) ∪ A 13)
  rw [Set.ncard_union_eq d2, Set.ncard_union_eq d1, hG] at hs
  omega

theorem gWith_order6864_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 6864 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 6864 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hs⟩
    exact @false_of_simple_order6864 G hs hG
  simp [gWith, he]

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.gWith_order6864_simple_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.gWith_order6864_simple_eq_zero
