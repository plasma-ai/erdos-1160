module

public import Erdos1160.Order29120Involutions
public import Erdos1160.PrimeSylowElements
import all Erdos1160.Order1040InvolutionBudget
import Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# The three odd Sylow normalizers at order 29120

All three subgroups are self-centralizing. For each odd prime we count
the elements of that order and the factorizations of each into involutions.
-/

@[expose] public section

open Subgroup Erdos1160.SeedThirteen

namespace Erdos1160.Order29120

variable {G : Type} [Group G] [Fintype G] {p t : ℕ} [Fact p.Prime]

def PrimeData (G : Type) [Group G] (p t : ℕ) : Prop :=
  ∀ P : Sylow p G, Nat.card P = p ∧ Nat.card (centralizer (P : Set G)) = p ∧
    Nat.card (normalizer (P : Set G)) = p * t

omit [Fact p.Prime] in
theorem PrimeData.generator (h : PrimeData G p t) {x : G} (hx : orderOf x = p) :
    ∃ P : Sylow p G, zpowers x = P.toSubgroup ∧ centralizer ({x} : Set G) = zpowers x := by
  have hp : IsPGroup p (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  obtain ⟨P, hle⟩ := hp.exists_le_sylow
  have he : zpowers x = P.toSubgroup := eq_of_le_of_card_ge hle (by
    rw [Nat.card_zpowers, hx, (h P).1])
  refine ⟨P, he, Eq.symm (eq_of_le_of_card_ge (zpowers_le.mpr
    (mem_centralizer_singleton_iff.mpr rfl)) ?_)⟩
  have hc := (h P).2.1
  change Nat.card (centralizer (P.toSubgroup : Set G)) = p at hc
  rw [← he, zpowers_eq_closure, centralizer_closure] at hc
  rw [hc, Nat.card_zpowers, hx]

theorem PrimeData.dvd (h : PrimeData G p t) {z : G}
    (hd : p ∣ Nat.card (centralizer ({z} : Set G))) : orderOf z ∣ p := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({z} : Set G)) p hd
  have ho : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans hx
  obtain ⟨_, _, hc⟩ := h.generator ho
  have hz : z ∈ centralizer ({(x : G)} : Set G) :=
    mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp x.property).symm
  rw [hc] at hz
  simpa only [Nat.card_zpowers, ho] using (zpowers (x : G)).orderOf_dvd_natCard hz

theorem PrimeData.elements (h : PrimeData G p t) (hG : Nat.card G = 29120) :
    29120 / (p * t) * (p - 1) ≤ Nat.card {x : G // orderOf x = p} := by
  let P : Sylow p G := default
  have hc := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hG] at hc
  have hp : 0 < Nat.card (normalizer (P : Set G)) := Nat.card_pos
  rw [(h P).2.2] at hp hc
  rw [← hc, Nat.mul_div_cancel_left _ hp]
  exact sylow_card_mul_pred_le_card_orderOf fun Q => (h Q).1

theorem PrimeData.products (h : PrimeData G p t) (hp : 2 < p) (ht : 2 ∣ t)
    {z : G} (hz : ∀ y : G, orderOf y = 2 → IsConj z y) {x : G} (hx : orderOf x = p) :
    MonoidAlgebra.classMulCoeff G (ConjClasses.mk z) (ConjClasses.mk z) (ConjClasses.mk x) = p := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, he, hc⟩ := h.generator hx
  have hn : 2 ∣ Nat.card (normalizer (P : Set G)) := by
    rw [(h P).2.2]
    exact dvd_mul_of_dvd_right ht _
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (P : Set G)) 2 hn
  have ho : orderOf (y : G) = 2 := (Subgroup.orderOf_coe y).trans hy
  have hs : (y : G) ^ 2 = 1 := ho ▸ pow_orderOf_eq_one (y : G)
  have hn' : (y : G) ∉ centralizer (P : Set G) := by
    intro hy'
    have hd := (centralizer (P : Set G)).orderOf_dvd_natCard hy'
    rw [ho, (h P).2.1] at hd
    exact ((Fact.out : p.Prime).odd_of_ne_two (by omega)).not_two_dvd_nat hd
  have hi := (involution_centralizes_or_inverts_prime_subgroup P.toSubgroup
    (h P).1 hs y.property).resolve_left hn'
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr (hz y ho)]
  exact classMulCoeff_square_eq_prime_of_inverts hp x y hx ho (hi x (he ▸ mem_zpowers x)) hc

variable [IsSimpleGroup G]

theorem seven (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) : PrimeData G 7 2 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact seven_29120.normalizer (by decide) (by decide) rfl (by decide) hG hns

theorem thirteen (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) : PrimeData G 13 4 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact thirteen_29120.normalizer (by decide) (by decide) rfl (by decide) hG hns

theorem involution_card (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {y : G} (hy : orderOf y = 2) : Nat.card (centralizer ({y} : Set G)) = 64 := by
  obtain ⟨z, _, hc, hall⟩ := involution_class hG hns
  exact (card_centralizer_eq_of_isConj (hall y hy)).symm.trans hc

theorem five (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) : PrimeData G 5 4 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro P
  obtain ⟨hP, hN, hr, hcond⟩ :=
    actual_incidence_conditions 3 (by decide) hG (a := 5824) rfl (by decide) hns P
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP])
  have ho : orderOf (x : G) = 5 := (Subgroup.orderOf_coe x).trans hx
  let C := centralizer ({(x : G)} : Set G)
  have hC : centralizer (P : Set G) = C := by
    have he : zpowers (x : G) = P.toSubgroup :=
      eq_of_le_of_card_ge (zpowers_le.mpr x.property) (by rw [Nat.card_zpowers, ho, hP])
    change centralizer (P.toSubgroup : Set G) = _
    rw [← he, zpowers_eq_closure, centralizer_closure]
  have h₂ : ¬ 2 ∣ Nat.card C := by
    intro hd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 hd
    have hy' : orderOf (y : G) = 2 := (Subgroup.orderOf_coe y).trans hy
    have hm : (x : G) ∈ centralizer ({(y : G)} : Set G) :=
      mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp y.property).symm
    have hd' := (centralizer ({(y : G)} : Set G)).orderOf_dvd_natCard hm
    rw [ho, involution_card hG hns hy'] at hd'
    exact (by decide : ¬ 5 ∣ 64) hd'
  have h₇ : ¬ 7 ∣ Nat.card C := fun hd =>
    (by decide : ¬ 5 ∣ 7) (ho ▸ (seven hG hns).dvd (z := x) hd)
  have h₁₃ : ¬ 13 ∣ Nat.card C := fun hd =>
    (by decide : ¬ 5 ∣ 13) (ho ▸ (thirteen hG hns).dvd (z := x) hd)
  have h₅ := C.orderOf_dvd_natCard (show (x : G) ∈ C from mem_centralizer_singleton_iff.mpr rfl)
  rw [ho] at h₅
  have hd := C.card_subgroup_dvd_card
  rw [hG] at hd
  have test : ∀ c ∈ socleFactoredDivisors 29120, 5 ∣ c → ¬ 2 ∣ c → ¬ 7 ∣ c → ¬ 13 ∣ c →
      c = 5 := by decide +kernel
  rw [socleFactoredDivisors_eq] at test
  have hc := test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) h₅ h₂ h₇ h₁₃
  obtain ⟨he, ht, hl⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hC, hc, hN] at he
  refine ⟨hP, hC ▸ hc, hN.trans ?_⟩
  have check : ∀ r ∈ socleFactoredDivisors 5824, primeSylowIncidenceConditions 3 29120 5 r →
      ∀ t ∈ (4 : ℕ).divisors, 1 < t → 5 * t = 29120 / r → 29120 / r = 5 * 4 := by decide +kernel
  rw [socleFactoredDivisors_eq] at check
  exact check _ hr hcond _ (Nat.mem_divisors.mpr ⟨ht, by decide⟩) hl he

end Erdos1160.Order29120
