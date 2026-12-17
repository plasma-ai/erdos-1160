module

public import Erdos1160.Order4080SylowThree
import Erdos1160.PrimeSingularElements
import Erdos1160.TISylowCount
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Seventeen Sylow two subgroups at simple order 4080
-/

@[expose] public section

namespace Erdos1160

private theorem odd_prime_not_dvd_involution_centralizer {G : Type*} [Group G] [Finite G]
    {p c : ℕ} [Fact p.Prime] (hp : Nat.Coprime 2 p) (hc : ¬ 2 ∣ c)
    (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hC : ∀ P : Sylow p G, Nat.card (Subgroup.centralizer (P : Set G)) = c)
    {z : G} (hz : orderOf z = 2) : ¬ p ∣ Nat.card (Subgroup.centralizer ({z} : Set G)) := by
  intro hd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.centralizer ({z} : Set G)) p hd
  have ht : orderOf (y : G) = p := (Subgroup.orderOf_coe y).trans hy
  have hcomm : Commute z (y : G) := (Subgroup.mem_centralizer_singleton_iff.mp y.property).symm
  have hprod : orderOf (z * (y : G)) = 2 * p := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz, ht]; exact hp), hz, ht]
  obtain ⟨P, hmem⟩ := exists_sylow_centralized_of_prime_dvd_orderOf hP (z * (y : G))
    (by rw [hprod]; exact dvd_mul_left _ _)
  have hh := (Subgroup.centralizer (P : Set G)).orderOf_dvd_natCard hmem
  rw [hprod, hC] at hh
  exact hc ((dvd_mul_right 2 p).trans hh)

/-- The odd centralizers force a single class of 255 involutions and seventeen Sylow twos. -/
theorem order4080_simple_sylow_two {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4080) (hns : ¬ Group.IsSolvable G) : Nat.card (Sylow 2 G) = 17 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h17, h5, hc17, hc5⟩ := order4080_simple_sylow_five_seventeen hG hns
  obtain ⟨h3, hc3⟩ := order4080_simple_sylow_three hG hns
  have hcard2 (P : Sylow 2 G) : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 255) hG (by decide)).1
  have hcard3 (P : Sylow 3 G) : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1360) hG (by decide)).1
  have hcard5 (P : Sylow 5 G) : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 816) hG (by decide)).1
  have hcard17 (P : Sylow 17 G) : Nat.card P = 17 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  let X : Set G := {x | orderOf x = 3}
  let Y : Set G := {x | 5 ∣ orderOf x}
  let U : Set G := {x | orderOf x = 17}
  let I : Set G := {1}
  let R : Set G := (X ∪ Y ∪ U ∪ I)ᶜ
  have hX : 272 ≤ X.ncard := by
    rw [← Nat.card_coe_set_eq]
    change 272 ≤ Nat.card {x : G // orderOf x = 3}
    simpa only [h3, Nat.reduceMul, Nat.reduceSub] using sylow_card_mul_pred_le_card_orderOf hcard3
  have hY : 1632 ≤ Y.ncard := by
    rw [← Nat.card_coe_set_eq]
    change 1632 ≤ Nat.card {x : G // 5 ∣ orderOf x}
    simpa only [h5, Nat.reduceMul, Nat.reduceSub] using
      sylow_card_mul_pred_mul_le_card_prime_singular (by decide : Nat.Coprime 5 3) hcard5 hc5
  have hU : 1920 ≤ U.ncard := by
    rw [← Nat.card_coe_set_eq]
    change 1920 ≤ Nat.card {x : G // orderOf x = 17}
    simpa only [h17, Nat.reduceMul, Nat.reduceSub] using sylow_card_mul_pred_le_card_orderOf hcard17
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun {x} hx hy =>
    (by decide : ¬ 5 ∣ 3) ((show orderOf x = 3 from hx) ▸ hy)
  have hXU : Disjoint X U := Set.disjoint_left.mpr fun {x} hx hu =>
    (by decide : (3 : ℕ) ≠ 17) ((show orderOf x = 3 from hx).symm.trans hu)
  have hYU : Disjoint Y U := Set.disjoint_left.mpr fun {x} hy hu =>
    (by decide : ¬ 5 ∣ 17) ((show orderOf x = 17 from hu) ▸ hy)
  have hI : Disjoint (X ∪ Y ∪ U) I := by
    rw [Set.disjoint_left]
    intro x hx hi
    obtain rfl := Set.mem_singleton_iff.mp hi
    rcases hx with (h | h) | h
    · exact (by simp : ¬ orderOf (1 : G) = 3) h
    · exact (by simp : ¬ 5 ∣ orderOf (1 : G)) h
    · exact (by simp : ¬ orderOf (1 : G) = 17) h
  have hremaining : R.ncard ≤ 255 := by
    have hh := Set.ncard_add_ncard_compl (X ∪ Y ∪ U ∪ I)
    have hdisj : Disjoint (X ∪ Y) U := disjoint_sup_left.mpr ⟨hXU, hYU⟩
    rw [Set.ncard_union_eq hI, Set.ncard_union_eq hdisj,
      Set.ncard_union_eq hXY, hG] at hh
    change X.ncard + Y.ncard + U.ncard + ({1} : Set G).ncard + R.ncard = 4080 at hh
    rw [Set.ncard_singleton] at hh
    omega
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG.symm ▸ (by decide : 2 ∣ 4080))
  let C := Subgroup.centralizer ({z} : Set G)
  have hCsmall : Nat.card C ≤ 16 := by
    have test : ∀ d ∈ (4080 : ℕ).divisors, ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 17 ∣ d → d ≤ 16 := by decide +kernel
    exact test _ (Nat.mem_divisors.mpr ⟨hG ▸ C.card_subgroup_dvd_card, by decide⟩)
      (odd_prime_not_dvd_involution_centralizer (by decide) (by decide) hcard3 hc3 hz)
      (odd_prime_not_dvd_involution_centralizer (by decide) (by decide) hcard5 hc5 hz)
      (odd_prime_not_dvd_involution_centralizer (by decide) (by decide) hcard17 hc17 hz)
  have hconj_order {x : G} (hc : x ∈ conjugatesOf z) : orderOf x = 2 := by
    obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    exact ((MulAut.conj a).orderOf_eq z).trans hz
  have htwo_ind {x : G} (hx : x ≠ 1) (ho : orderOf x ∣ 16) : x ∈ R := by
    intro hh
    rcases hh with ((h | h) | h) | h
    · exact (by decide : ¬ 3 ∣ 16) ((show orderOf x = 3 from h) ▸ ho)
    · exact (by decide : ¬ 5 ∣ 16) ((show 5 ∣ orderOf x from h).trans ho)
    · exact (by decide : ¬ 17 ∣ 16) ((show orderOf x = 17 from h) ▸ ho)
    · exact hx (Set.mem_singleton_iff.mp h)
  have hsub : conjugatesOf z ⊆ R := by
    intro x hx
    have ho := hconj_order hx
    exact htwo_ind (by rintro rfl; rw [orderOf_one] at ho; contradiction) (by rw [ho]; decide)
  have hzc : (conjugatesOf z).ncard = 255 := by
    apply Nat.le_antisymm ((Set.ncard_le_ncard hsub).trans hremaining)
    rw [← Subgroup.index_centralizer_eq_ncard]
    change 255 ≤ C.index
    have hh := Nat.mul_le_mul_right C.index hCsmall
    rw [C.card_mul_index, hG] at hh
    omega
  have hR : conjugatesOf z = R := Set.eq_of_subset_of_ncard_le hsub (hzc ▸ hremaining)
  have htwo_conj {x : G} (hx : x ≠ 1) (ho : orderOf x ∣ 16) : x ∈ conjugatesOf z :=
    hR.symm ▸ htwo_ind hx ho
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
      Nat.card (Subgroup.centralizer ({x} : Set G)) = 16 := by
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
  let Z : Set G := {x | x ≠ 1 ∧ orderOf x ∣ 16}
  have hZe : Z = conjugatesOf z := by
    apply le_antisymm
    · intro x hx
      exact htwo_conj hx.1 hx.2
    · intro x hx
      have ho := hconj_order hx
      change x ≠ 1 ∧ orderOf x ∣ 16
      rw [ho]
      refine ⟨?_, by decide⟩
      intro he
      rw [he, orderOf_one] at ho
      contradiction
  have hZ : Z.ncard = Nat.card (Sylow 2 G) * 15 := by
    rw [← Nat.card_coe_set_eq]
    exact card_nonidentity_prime_power_order_eq_sylow_mul_pred (p := 2) (k := 4) hcard2 hti2
  rw [hZe, hzc] at hZ
  omega

end Erdos1160
