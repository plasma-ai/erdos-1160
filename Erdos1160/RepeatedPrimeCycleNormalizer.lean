module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.SylowPrimeSuccessorKernel
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The normalizer of repeated prime cycles has a surjective sign map. -/
private theorem repeated_prime_cycles_normalizer {X : Type*} [Fintype X] [DecidableEq X]
    {p k : ℕ} [Fact p.Prime] (s : Perm X) (hs : orderOf s = p)
    (hk : 1 < k) (hc : Fintype.card X = k * p + 1)
    (hfix : Nat.card (Function.fixedPoints s) = 1) :
    let C := zpowers s
    let N := normalizer (C : Set (Perm X))
    Nat.card (Perm.sign.comp N.subtype).ker * 2 ∣ p ^ k * k.factorial * (p - 1) := by
  classical
  let C := zpowers s
  let N := normalizer (C : Set (Perm X))
  let f := Perm.sign.comp N.subtype
  have hC : Nat.card C = p := (Nat.card_zpowers s).trans hs
  have hp : p.Prime := Fact.out
  have ht := Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have hsum := s.sum_cycleType_le
  rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, hc] at hfix
  rw [hc] at hsum
  have hm : s.cycleType.sum = k * p := by omega
  have hsize : s.cycleType.card = k := by
    have he := hm
    rw [ht, Multiset.sum_replicate, nsmul_eq_mul] at he
    exact Nat.eq_of_mul_eq_mul_right hp.pos he
  have htype : s.cycleType = Multiset.replicate k p := by simpa only [hsize] using ht
  have hset : (Multiset.replicate k p).toFinset = {p} := by
    ext x
    simp [show k ≠ 0 by omega]
  have hcent : Nat.card (centralizer ({s} : Set (Perm X))) = p ^ k * k.factorial := by
    rw [Perm.nat_card_centralizer, hc, hm, htype, hset, Finset.prod_singleton,
      Multiset.prod_replicate, Multiset.count_replicate_self]
    simp
  let g := C.normalizerMonoidHom
  have hker : Nat.card g.ker = p ^ k * k.factorial := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set (Perm X)))).toEquiv]
    change Nat.card (centralizer ((zpowers s : Subgroup (Perm X)) : Set (Perm X))) = _
    rw [zpowers_eq_closure, centralizer_closure, hcent]
  have haut : Nat.card (MulAut C) = p - 1 := by
    let : IsCyclic C := isCyclic_of_prime_card hC
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime hp]
  have hN : Nat.card N ∣ p ^ k * k.factorial * (p - 1) := by
    rw [← Subgroup.card_ker_mul_card_range g, hker]
    exact Nat.mul_dvd_mul_left _ (haut ▸ g.range.card_subgroup_dvd_card)
  have hnot : ¬ centralizer ({s} : Set (Perm X)) ≤ alternatingGroup X := by
    intro h
    have hh := (Perm.centralizer_le_alternating_iff.mp h).2.2 p
    rw [htype, Multiset.count_replicate_self] at hh
    omega
  obtain ⟨x, hx, hh⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hcen : x ∈ centralizer (C : Set (Perm X)) := by
    change x ∈ centralizer ((zpowers s : Subgroup (Perm X)) : Set (Perm X))
    rwa [zpowers_eq_closure, centralizer_closure]
  let y : N := ⟨x, centralizer_le_normalizer _ hcen⟩
  have hsy : f y ≠ 1 := fun h => hh (Perm.mem_alternatingGroup.mpr h)
  have htwo : 2 ≤ Nat.card f.range := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨f y, ⟨y, rfl⟩⟩, 1, fun h => hsy (congrArg Subtype.val h)⟩⟩
  have hle : Nat.card f.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using f.range.card_le_card_group
  change Nat.card f.ker * 2 ∣ _
  rw [← show Nat.card f.range = 2 by omega, Subgroup.card_ker_mul_card_range f]
  exact hN

/-- The point stabilizer in a simple group's Sylow action lies in the even half
of the normalizer of the repeated prime cycles. -/
theorem two_mul_card_normalizer_dvd_of_repeated_sylow_cycles
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {p k : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hP : Nat.card P = p) (hk : 1 < k)
    (hc : Nat.card (Sylow p G) = k * p + 1) (hG : 2 < Nat.card G) :
    Nat.card (normalizer (P : Set G)) * 2 ∣ p ^ k * k.factorial * (p - 1) := by
  classical
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let H := normalizer (P : Set G)
  have hp : p.Prime := Fact.out
  have hpos : 0 < k * p := Nat.mul_pos (by omega) hp.pos
  have hf : Function.Injective f := injective_sylow_action_of_simple (by rw [hc]; omega)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  have hz' : orderOf (z : G) = p := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = (P : Subgroup G) := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', hP])
  let s := f z
  have hord : orderOf s = p := (orderOf_injective f hf _).trans hz'
  let C := zpowers s
  let N := normalizer (C : Set (Perm X))
  have hmap : P.toSubgroup.map f = C := (congrArg (Subgroup.map f) hzp.symm).trans (MonoidHom.map_zpowers f _)
  have hfix : Function.fixedPoints s = {P} := by
    ext Q
    change (z : G) • Q = Q ↔ Q = P
    constructor
    · intro he
      have hle : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
        rw [← hzp]
        exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp he)
      have hi := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at hi
      exact Sylow.ext (P.is_maximal' Q.isPGroup' (hi.le.trans inf_le_right))
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
  have hsub : H.map f ≤ N := by
    change H.map f ≤ normalizer (C : Set (Perm X))
    rw [← hmap]
    exact Subgroup.le_normalizer_map f
  let S := H.map f
  let u := Perm.sign.comp N.subtype
  have hle : S.subgroupOf N ≤ u.ker := by
    intro y hy
    obtain ⟨x, _, he⟩ := (show (y : Perm X) ∈ S from hy)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (y : Perm X) = 1
    rw [← he]
    exact sign_eq_one_of_simple_of_two_lt_card hG f x
  have hdiv := Subgroup.card_dvd_of_le hle
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub).toEquiv,
    show Nat.card S = Nat.card H from Subgroup.card_map_of_injective hf] at hdiv
  exact (Nat.mul_dvd_mul hdiv (dvd_refl 2)).trans (repeated_prime_cycles_normalizer s hord hk
    (Nat.card_eq_fintype_card.symm.trans hc) (by rw [hfix]; simp))

/-- A finite divisor test for a simple group with a Sylow subgroup of prime order. -/
theorem false_of_repeated_sylow_normalizer_test {n p q : ℕ} (hp : p.Prime)
    (hn : 2 < n) (hprod : n = p * q) (hpq : ¬ p ∣ q)
    (ht : ∀ r ∈ q.divisors, 1 < r → r ≡ 1 [MOD p] →
      ¬ (n / r).Coprime (p - 1) → (r = p + 1 → n / r ∣ p * (p - 1)) →
      let k := (r - 1) / p
      1 < k ∧ r = k * p + 1 ∧ ¬ (n / r) * 2 ∣ p ^ k * k.factorial * (p - 1))
    (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let r := Nat.card X
  let N := normalizer (P : Set G)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := q)
    (by simpa using hG.trans hprod) hpq
  rw [pow_one] at hP
  have hdiv : r ∣ q := hi ▸ P.card_dvd_index
  have hpos : 0 < r := Nat.card_pos
  have hr : 1 < r := lt_of_le_of_ne (by omega) (Ne.symm (false_of_unique_prime_sylow hns P hP))
  have hN : Nat.card N = n / r := by
    have hh : Nat.card N * r = n := by
      rw [show r = N.index from P.card_eq_index_normalizer, card_mul_index, hG]
    rw [← hh, Nat.mul_div_cancel _ hpos]
  have hsucc (hs : r = p + 1) : n / r ∣ p * (p - 1) := by
    have hf : Function.Injective f := injective_sylow_action_of_simple hr
    let C := P.toSubgroup.map f
    have hC : Nat.card C = p := (card_map_of_injective hf).trans hP
    rw [← hN, ← card_map_of_injective (K := N) hf]
    exact (card_dvd_of_le (le_normalizer_map f (H := P.toSubgroup))).trans
      (card_normalizer_prime_perm_succ_dvd hp (Nat.card_eq_fintype_card.symm.trans hs) C hC)
  obtain ⟨hk, he, hbad⟩ := ht r (Nat.mem_divisors.mpr ⟨hdiv, hi ▸ P.toSubgroup.index_ne_zero_of_finite⟩)
    hr (card_sylow_modEq_one p G)
    (fun h => false_of_coprime_prime_sylow_normalizer hns P hP (hN.symm ▸ h)) hsucc
  apply hbad
  rw [← hN]
  exact two_mul_card_normalizer_dvd_of_repeated_sylow_cycles P hP hk he (hG ▸ hn)

end Erdos1160
