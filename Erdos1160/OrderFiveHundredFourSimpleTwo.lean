module

public import Erdos1160.TISylowCount
public import Mathlib.GroupTheory.Subgroup.Simple
import Erdos1160.OrderFiveHundredFourOddSylows
import Erdos1160.OrderFiveHundredFourSevenCentralizer
import Erdos1160.PrimeSylowElements
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Nine Sylow two subgroups at order 504

An involution in the center of a Sylow two subgroup has a conjugacy class of
size 63. Its class exhausts the elements outside the two odd Sylow families
and the identity. This yields trivial intersections and the Sylow two count.
-/

@[expose] public section

namespace Erdos1160

private theorem not_dvd_centralizer_of_order_two {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime] (hp : ¬ 2 ∣ p ^ a)
    (hcard : ∀ P : Sylow p G, Nat.card P = p ^ a)
    (hC : ∀ (P : Sylow p G) {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) →
      Subgroup.centralizer ({x} : Set G) = (P : Subgroup G))
    {z : G} (hz : orderOf z = 2) : ¬ p ∣ Nat.card (Subgroup.centralizer ({z} : Set G)) := by
  intro hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.centralizer ({z} : Set G)) p hd
  let y : G := x
  have hy : orderOf y = p := (Subgroup.orderOf_coe x).trans hx
  have hyne : y ≠ 1 := fun he => (Fact.out : Nat.Prime p).ne_one (hy.symm.trans (he ▸ orderOf_one))
  have hyP : IsPGroup p (Subgroup.zpowers y) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hy, pow_one])
  obtain ⟨P, hle⟩ := hyP.exists_le_sylow
  have hzy : z ∈ Subgroup.centralizer ({y} : Set G) := by
    have hcomm := Subgroup.mem_centralizer_singleton_iff.mp x.property
    exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm
  rw [hC P hyne (hle (Subgroup.mem_zpowers y))] at hzy
  have hzd := (P : Subgroup G).orderOf_dvd_natCard hzy
  rw [hz, hcard P] at hzd
  exact hp hzd

private theorem exists_central_involution {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hP : Nat.card P = 8) :
    ∃ z : G, orderOf z = 2 ∧ (P : Subgroup G) ≤ Subgroup.centralizer ({z} : Set G) := by
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP]; decide)
  let Z := Subgroup.center P
  let : Nontrivial Z := P.isPGroup'.center_nontrivial
  have hZpos : 1 < Nat.card Z := Finite.one_lt_card
  obtain ⟨k, hk⟩ := (P.isPGroup'.to_subgroup Z).exists_card_eq
  have hZd : 2 ∣ Nat.card Z := by
    cases k with
    | zero => simp [hk] at hZpos
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left 2 (2 ^ k)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Z) 2 hZd
  let t : G := ((z : P) : G)
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe (z : P)).trans ((Subgroup.orderOf_coe z).trans hz)
  refine ⟨t, ht, ?_⟩
  intro x hx
  have h := Subgroup.mem_center_iff.mp z.property (⟨x, hx⟩ : P)
  exact Subgroup.mem_centralizer_singleton_iff.mpr (congrArg (fun u : P => (u : G)) h)

private theorem centralizer_card_eight {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 504) {z : G} (h8 : 8 ∣ Nat.card (Subgroup.centralizer ({z} : Set G)))
    (h3 : ¬ 3 ∣ Nat.card (Subgroup.centralizer ({z} : Set G)))
    (h7 : ¬ 7 ∣ Nat.card (Subgroup.centralizer ({z} : Set G))) :
    Nat.card (Subgroup.centralizer ({z} : Set G)) = 8 := by
  let C := Subgroup.centralizer ({z} : Set G)
  obtain ⟨k, hk⟩ := h8
  have hd : Nat.card C ∣ 504 := hG ▸ C.card_subgroup_dvd_card
  have hkd : k ∣ 63 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp
    exact hk ▸ hd
  have htest : ∀ t : Fin 64, t.val ∣ 63 → ¬ 3 ∣ 8 * t.val → ¬ 7 ∣ 8 * t.val → t.val = 1 := by
    decide +kernel
  have hke : k = 1 :=
    htest ⟨k, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkd)⟩ hkd (hk ▸ h3) (hk ▸ h7)
  exact hk.trans (by rw [hke])

/-- Trivial Sylow three intersections and odd centralizers of odd prime-power
    elements force nine Sylow two subgroups at order 504. -/
theorem order_five_hundred_four_card_sylow_two_of_odd_centralizers
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 504)
    (h3 : Nat.card (Sylow 3 G) = 28) (h7 : Nat.card (Sylow 7 G) = 36)
    (hti3 : ∀ {P Q : Sylow 3 G} {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) →
      x ∈ (Q : Subgroup G) → P = Q)
    (hC3 : ∀ (P : Sylow 3 G) {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) →
      Subgroup.centralizer ({x} : Set G) = (P : Subgroup G))
    (hC7 : ∀ (P : Sylow 7 G) {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) →
      Subgroup.centralizer ({x} : Set G) = (P : Subgroup G)) :
    Nat.card (Sylow 2 G) = 9 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hcard2 (P : Sylow 2 G) : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 63) hG (by decide)).1
  have hcard3 (P : Sylow 3 G) : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 56) hG (by decide)).1
  have hcard7 (P : Sylow 7 G) : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1
  let P : Sylow 2 G := Classical.choice inferInstance
  obtain ⟨z, hz, hzP⟩ := exists_central_involution P (hcard2 P)
  let C := Subgroup.centralizer ({z} : Set G)
  have hCcard : Nat.card C = 8 := centralizer_card_eight hG
    (hcard2 P ▸ Subgroup.card_dvd_of_le hzP)
    (not_dvd_centralizer_of_order_two (p := 3) (a := 2) (by decide) hcard3 hC3 hz)
    (not_dvd_centralizer_of_order_two (p := 7) (a := 1) (by decide) hcard7 hC7 hz)
  have hzc : (conjugatesOf z).ncard = 63 := by
    rw [← Subgroup.index_centralizer_eq_ncard]
    change C.index = 63
    have hp := C.card_mul_index
    rw [hCcard, hG] at hp
    omega
  let X : Set G := {x | x ≠ 1 ∧ orderOf x ∣ 9}
  let Y : Set G := {x | orderOf x = 7}
  let I : Set G := {1}
  let R : Set G := (X ∪ Y ∪ I)ᶜ
  have hX : X.ncard = 224 := by
    rw [← Nat.card_coe_set_eq]
    have h := card_nonidentity_prime_power_order_eq_sylow_mul_pred (p := 3) (k := 2) hcard3 hti3
    rw [h3] at h
    exact h
  have hY : 216 ≤ Y.ncard := by
    rw [← Nat.card_coe_set_eq]
    have h := sylow_card_mul_pred_le_card_orderOf hcard7
    rw [h7] at h
    exact h
  have hXY : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hd := hx.2
    change orderOf x = 7 at hy
    rw [hy] at hd
    exact (by decide : ¬ 7 ∣ 9) hd
  have hI : Disjoint (X ∪ Y) I := by
    rw [Set.disjoint_left]
    intro x hx hI
    obtain rfl := Set.mem_singleton_iff.mp hI
    rcases hx with hx | hy
    · exact hx.1 rfl
    · exact (by simp : ¬ orderOf (1 : G) = 7) hy
  have hremaining : R.ncard ≤ 63 := by
    have h := Set.ncard_add_ncard_compl (X ∪ Y ∪ I)
    rw [Set.ncard_union_eq hI, Set.ncard_union_eq hXY, hX, hG] at h
    change 224 + Y.ncard + ({1} : Set G).ncard + R.ncard = 504 at h
    rw [Set.ncard_singleton] at h
    omega
  have hconj_order {x : G} (hc : x ∈ conjugatesOf z) : orderOf x = 2 := by
    obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    exact ((MulAut.conj a).orderOf_eq z).trans hz
  have hconj_ind : conjugatesOf z ⊆ R := by
    intro x hx
    have ho := hconj_order hx
    intro hbad
    rcases hbad with (hbad | hbad) | hbad
    · have hd := hbad.2
      rw [ho] at hd
      exact (by decide : ¬ 2 ∣ 9) hd
    · exact (by decide : (2 : ℕ) ≠ 7) (ho.symm.trans hbad)
    · obtain rfl := Set.mem_singleton_iff.mp hbad
      exact (by decide : (1 : ℕ) ≠ 2) (orderOf_one.symm.trans ho)
  have hR : conjugatesOf z = R := Set.eq_of_subset_of_ncard_le hconj_ind (hzc ▸ hremaining)
  have htwo_conj {x : G} (hx : x ≠ 1) (hord : orderOf x ∣ 8) : x ∈ conjugatesOf z := by
    rw [hR]
    intro hbad
    rcases hbad with (hbad | hbad) | hbad
    · have hd := Nat.dvd_gcd hord hbad.2
      exact hx (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
    · have ho : orderOf x = 7 := hbad
      rw [ho] at hord
      exact (by decide : ¬ 7 ∣ 8) hord
    · exact hx (Set.mem_singleton_iff.mp hbad)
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
      Nat.card (Subgroup.centralizer ({x} : Set G)) = 8 := by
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
  let Z : Set G := {x | x ≠ 1 ∧ orderOf x ∣ 8}
  have hZe : Z = conjugatesOf z := by
    apply le_antisymm
    · intro x hx
      exact htwo_conj hx.1 hx.2
    · intro x hx
      have ho := hconj_order hx
      change x ≠ 1 ∧ orderOf x ∣ 8
      rw [ho]
      refine ⟨?_, by decide⟩
      intro he
      rw [he, orderOf_one] at ho
      contradiction
  have hZ : Z.ncard = Nat.card (Sylow 2 G) * 7 := by
    rw [← Nat.card_coe_set_eq]
    exact card_nonidentity_prime_power_order_eq_sylow_mul_pred (p := 2) (k := 3) hcard2 hti2
  rw [hZe, hzc] at hZ
  omega

/-- A simple group of order 504 has exactly nine Sylow two subgroups. -/
theorem order_five_hundred_four_simple_card_sylow_two {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 504) : Nat.card (Sylow 2 G) = 9 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact order_five_hundred_four_card_sylow_two_of_odd_centralizers hG
    (order_five_hundred_four_simple_card_sylow_three hG)
    (order_five_hundred_four_simple_card_sylow_seven hG)
    (fun hx hP hQ => order_five_hundred_four_simple_sylow_three_ti hG hx hP hQ)
    (fun P {_} hx hP => order_five_hundred_four_centralizer_of_sylow_three hG P hx hP)
    (fun P {_} hx hP => centralizer_nonidentity_of_sylow_seven_eq hG P hP hx)

end Erdos1160

/-- info: 'Erdos1160.order_five_hundred_four_card_sylow_two_of_odd_centralizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_five_hundred_four_card_sylow_two_of_odd_centralizers

/-- info: 'Erdos1160.order_five_hundred_four_simple_card_sylow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_five_hundred_four_simple_card_sylow_two
