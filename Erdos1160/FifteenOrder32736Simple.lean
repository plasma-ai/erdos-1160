module

public import Erdos1160.FifteenPrimePairModels
public import Erdos1160.SylowMarkedTwoGenerators
import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.Order1680PrimaryCount
import Erdos1160.Order1680SimpleNormalizers
import Erdos1160.PrimeSylowCentralizerDivisibility
import Erdos1160.TISylowCount
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Finset.NatDivisors

/-! # A degree-33 action for a simple group of order 32736 -/

@[expose] public section

open Subgroup Equiv
open scoped Pointwise

namespace Erdos1160.SeedFifteen

private theorem divisors_eq_products (n : ℕ) (hn : n ≠ 0) :
    n.divisors = (n.primeFactorsList.map Nat.divisors).prod := by
  rw [← List.nat_divisors_prod, Nat.prod_primeFactorsList hn]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem centralizer_of_range_gcd {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p n c : ℕ} [Fact p.Prime] (hns : ¬ Group.IsSolvable G) (P : Sylow p G)
    (hP : Nat.card P = p) (hn : Nat.card (normalizer (P : Set G)) = n)
    (hgcd : Nat.gcd n (p - 1) = 2) (he : n = c * 2) :
    Nat.card (centralizer (P : Set G)) = c := by
  obtain ⟨hm, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hn] at hm
  have hdN : Nat.card P.toSubgroup.normalizerMonoidHom.range ∣ n :=
    ⟨_, hm.symm.trans (Nat.mul_comm _ _)⟩
  have htwo := ((Nat.dvd_prime Nat.prime_two).mp (hgcd ▸ Nat.dvd_gcd hdN hd)).resolve_left
    (by omega)
  rw [htwo, he] at hm
  omega

private theorem sylow_two_count (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 32736) :
    Nat.card (Sylow 2 G) = 33 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hp : Nat.Prime 32736 := hG ▸ IsSimpleGroup.prime_card
    rcases (Nat.dvd_prime hp).mp (by decide : 2 ∣ 32736) with h | h <;> omega
  have h3 (P : Sylow 3 G) := actual_incidence_conditions (a := 10912) 0
    (by decide : 2 < 32736) hG (by decide) (by decide) hns P
  have h11 (P : Sylow 11 G) := actual_incidence_conditions (a := 2976) 0
    (by decide : 2 < 32736) hG (by decide) (by decide) hns P
  have h31 (P : Sylow 31 G) := actual_incidence_conditions (a := 1056) 0
    (by decide : 2 < 32736) hG (by decide) (by decide) hns P
  have n11 : Nat.card (Sylow 11 G) = 496 := by
    have ht : ∀ r ∈ (2976 : ℕ).divisors, primeSylowIncidenceConditions 0 32736 11 r →
        r = 496 := by
      rw [divisors_eq_products 2976 (by decide)]
      decide +kernel
    exact ht _ (h11 default).2.2.1 (h11 default).2.2.2
  have n31 : Nat.card (Sylow 31 G) = 528 := by
    have ht : ∀ r ∈ (1056 : ℕ).divisors, primeSylowIncidenceConditions 0 32736 31 r →
        r = 528 := by
      rw [divisors_eq_products 1056 (by decide)]
      decide +kernel
    exact ht _ (h31 default).2.2.1 (h31 default).2.2.2
  have n3 : Nat.card (Sylow 3 G) = 496 := by
    let Q : Sylow 11 G := default
    have h := linkedSylowIncidence_of_actual (fun S => (h3 S).1) (fun S => (h3 S).2.1)
      Q (h11 Q).1 (h11 Q).2.1
    rw [n11] at h
    have ht : ∀ r ∈ (10912 : ℕ).divisors, primeSylowIncidenceConditions 0 32736 3 r →
        linkedSylowIncidence 32736 3 11 r 496 → r = 496 := by
      rw [divisors_eq_products 10912 (by decide)]
      decide +kernel
    exact ht _ (h3 default).2.2.1 (h3 default).2.2.2 h
  have c3 (P : Sylow 3 G) : Nat.card (centralizer (P : Set G)) = 33 :=
    centralizer_of_range_gcd (n := 66) hns P (h3 P).1 (by simpa only [n3] using (h3 P).2.1)
      (by decide) (by decide)
  have c11 (P : Sylow 11 G) : Nat.card (centralizer (P : Set G)) = 33 :=
    centralizer_of_range_gcd (n := 66) hns P (h11 P).1 (by simpa only [n11] using (h11 P).2.1)
      (by decide) (by decide)
  have c31 (P : Sylow 31 G) : Nat.card (centralizer (P : Set G)) = 31 :=
    centralizer_of_range_gcd (n := 62) hns P (h31 P).1 (by simpa only [n31] using (h31 P).2.1)
      (by decide) (by decide)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ (by decide : 2 ∣ 32736))
  let C := centralizer ({z} : Set G)
  have hc3 : ¬3 ∣ Nat.card C := not_dvd_element_centralizer_of_prime_sylow
    (fun P => (h3 P).1) c3 z (by rw [hz]; decide)
  have hc11 : ¬11 ∣ Nat.card C := not_dvd_element_centralizer_of_prime_sylow
    (fun P => (h11 P).1) c11 z (by rw [hz]; decide)
  have hc31 : ¬31 ∣ Nat.card C := not_dvd_element_centralizer_of_prime_sylow
    (fun P => (h31 P).1) c31 z (by rw [hz]; decide)
  have hCle : Nat.card C ≤ 32 := by
    have ht : ∀ d ∈ (32736 : ℕ).divisors, ¬3 ∣ d → ¬11 ∣ d → ¬31 ∣ d → d ≤ 32 := by
      rw [divisors_eq_products 32736 (by decide)]
      decide +kernel
    exact ht _ (Nat.mem_divisors.mpr ⟨hG ▸ C.card_subgroup_dvd_card, by decide⟩) hc3 hc11 hc31
  let A : Set G := {x | orderOf x = 3}
  let B : Set G := {x | 11 ∣ orderOf x}
  let D : Set G := {x | orderOf x = 31}
  let R : Set G := (((A ∪ B) ∪ D) ∪ {1})ᶜ
  have hA : 992 ≤ A.ncard := by
    rw [← Nat.card_coe_set_eq]
    have h := sylow_card_mul_pred_le_card_orderOf (fun P => (h3 P).1)
    rw [n3] at h
    exact h
  have hB : 14880 ≤ B.ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 11) (m := 2976) (c := 3)
      hG (by decide) c11
    rwa [n11] at h
  have hD : 15840 ≤ D.ncard := by
    rw [← Nat.card_coe_set_eq]
    have h := sylow_card_mul_pred_le_card_orderOf (fun P => (h31 P).1)
    rw [n31] at h
    exact h
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x (hx : orderOf x = 3) (hy : 11 ∣ orderOf x)
    exact (by decide : ¬11 ∣ 3) (hx ▸ hy)
  have hAD : Disjoint A D := by
    rw [Set.disjoint_left]
    intro x (hx : orderOf x = 3) (hy : orderOf x = 31)
    omega
  have hBD : Disjoint B D := by
    rw [Set.disjoint_left]
    intro x (hx : 11 ∣ orderOf x) (hy : orderOf x = 31)
    exact (by decide : ¬11 ∣ 31) (hy ▸ hx)
  have hI : Disjoint ((A ∪ B) ∪ D) ({1} : Set G) := by
    rw [Set.disjoint_left]
    intro x hx h
    obtain rfl := Set.mem_singleton_iff.mp h
    rcases hx with (h | h) | h
    · exact (by simp [A] : (1 : G) ∉ A) h
    · exact (by simp [B] : (1 : G) ∉ B) h
    · exact (by simp [D] : (1 : G) ∉ D) h
  have hABD : Disjoint (A ∪ B) D := disjoint_sup_left.mpr ⟨hAD, hBD⟩
  have hRle : R.ncard ≤ 1023 := by
    have h := Set.ncard_add_ncard_compl (((A ∪ B) ∪ D) ∪ {1})
    rw [Set.ncard_union_eq hI, Set.ncard_union_eq hABD,
      Set.ncard_union_eq hAB, Set.ncard_singleton, hG] at h
    change A.ncard + B.ncard + D.ncard + 1 + R.ncard = 32736 at h
    omega
  have hconj_order {x : G} (hc : x ∈ conjugatesOf z) : orderOf x = 2 := by
    obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    exact ((MulAut.conj a).orderOf_eq z).trans hz
  have htwoR {x : G} (hne : x ≠ 1) (hord : orderOf x ∣ 32) : x ∈ R := by
    intro h
    rcases h with ((h | h) | h) | h
    · exact (by decide : ¬3 ∣ 32) ((show orderOf x = 3 from h) ▸ hord)
    · exact (by decide : ¬11 ∣ 32) ((show 11 ∣ orderOf x from h).trans hord)
    · exact (by decide : ¬31 ∣ 32) ((show orderOf x = 31 from h) ▸ hord)
    · exact hne (Set.mem_singleton_iff.mp h)
  have hsub : conjugatesOf z ⊆ R := by
    intro x hx
    have ho := hconj_order hx
    exact htwoR (by rintro rfl; simp at ho) (ho ▸ (by decide : 2 ∣ 32))
  have hzc : (conjugatesOf z).ncard = 1023 := by
    have hle := (Set.ncard_le_ncard hsub).trans hRle
    have hm := C.card_mul_index
    change Nat.card C * (centralizer ({z} : Set G)).index = Nat.card G at hm
    rw [Subgroup.index_centralizer_eq_ncard, hG] at hm
    have h := Nat.mul_le_mul_right (conjugatesOf z).ncard hCle
    omega
  have hR : conjugatesOf z = R := Set.eq_of_subset_of_ncard_le hsub (hzc ▸ hRle)
  have htwo_conj {x : G} (hx : x ≠ 1) (ho : orderOf x ∣ 32) : x ∈ conjugatesOf z := by
    rw [hR]
    exact htwoR hx ho
  have hcard2 (P : Sylow 2 G) : Nat.card P = 32 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 1023) hG (by decide)).1
  have hsquare (Q : Sylow 2 G) {x : G} (hx : x ∈ (Q : Subgroup G)) : x ^ 2 = 1 := by
    by_cases he : x = 1
    · simp [he]
    · have hd := (Q : Subgroup G).orderOf_dvd_natCard hx
      rw [hcard2 Q] at hd
      rw [← hconj_order (htwo_conj he hd)]
      exact pow_orderOf_eq_one x
  have hle_center (Q : Sylow 2 G) {x : G} (hx : x ∈ (Q : Subgroup G)) :
      (Q : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) := by
    intro y hy
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hinv {v : G} (hv : v ∈ (Q : Subgroup G)) : v⁻¹ = v :=
      inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsquare Q hv)
    calc
      y * x = (y * x)⁻¹ := (hinv ((Q : Subgroup G).mul_mem hy hx)).symm
      _ = x * y := by rw [mul_inv_rev, hinv hx, hinv hy]
  have hcard_center {x : G} (hx : x ∈ conjugatesOf z) :
      Nat.card (Subgroup.centralizer ({x} : Set G)) = 32 := by
    have hi := Subgroup.index_centralizer_eq_ncard x
    rw [← (show IsConj z x from hx).conjugatesOf_eq, hzc] at hi
    have hp := (Subgroup.centralizer ({x} : Set G)).card_mul_index
    rw [hi, hG] at hp
    omega
  have hti2 {Q T : Sylow 2 G} {x : G} (hx : x ≠ 1) (hQ : x ∈ (Q : Subgroup G))
      (hT : x ∈ (T : Subgroup G)) : Q = T := by
    have hd := (Q : Subgroup G).orderOf_dvd_natCard hQ
    rw [hcard2 Q] at hd
    have hh := hcard_center (htwo_conj hx hd)
    apply Sylow.ext
    exact (Subgroup.eq_of_le_of_card_ge (hle_center Q hQ) (hh.trans (hcard2 Q).symm).le).trans
      (Subgroup.eq_of_le_of_card_ge (hle_center T hT) (hh.trans (hcard2 T).symm).le).symm
  let Z : Set G := {x | x ≠ 1 ∧ orderOf x ∣ 32}
  have hZe : Z = conjugatesOf z := by
    apply le_antisymm
    · intro x hx
      exact htwo_conj hx.1 hx.2
    · intro x hx
      have ho := hconj_order hx
      change x ≠ 1 ∧ orderOf x ∣ 32
      rw [ho]
      refine ⟨?_, by decide⟩
      intro he
      rw [he, orderOf_one] at ho
      contradiction
  have hZ : Z.ncard = Nat.card (Sylow 2 G) * 31 := by
    rw [← Nat.card_coe_set_eq]
    exact card_nonidentity_prime_power_order_eq_sylow_mul_pred (p := 2) (k := 5) hcard2 hti2
  rw [hZe, hzc] at hZ
  omega

theorem gWith_order32736_simple_le :
    gWith (fun G => IsSimpleGroup G) 32736 ≤ 9762563248006594509753632 := by
  have htest : primePairDivisorTest 32736 31 3 := by
    unfold primePairDivisorTest
    rw [divisors_eq_products 32736 (by decide)]
    decide +kernel
  apply (simple_le_prime_pair_models (p := 31) (q := 3) (a := 1056) (d := 33)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) htest ?_).trans
    (by decide +kernel)
  intro G hi hG
  let : IsSimpleGroup G := hi
  let P : Sylow 2 G := default
  let H := normalizer (P : Set G)
  have hidx : H.index = 33 := P.card_eq_index_normalizer.symm.trans (sylow_two_count G hG)
  have hne : H ≠ ⊤ := fun h => (by decide : (1 : ℕ) ≠ 33)
    (((congrArg Subgroup.index h).trans index_top).symm.trans hidx)
  exact exists_embedding_of_simple_subgroup_index H hne hidx

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order32736_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order32736_simple_le
