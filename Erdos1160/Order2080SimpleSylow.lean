module

public import Erdos1160.Order1040SimpleSylow
import all Erdos1160.Order1040SimpleSylow
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1040InvolutionCentralizers
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.EvenInvolutionFixedPoints

/-!
# Fixed Sylow five subgroups of involutions at order 2080
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

theorem order2080_card_sylow_five [Fact (Nat.Prime 5)] (hG : Nat.card G = 2080) :
    Nat.card (Sylow 5 G) = 26 := by
  let P : Sylow 5 G := default
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let Q : Sylow 13 G := default
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 416) hG (by decide)
  have hproper := order1040_sylow_proper P (by rw [hP, hG]; decide)
  have hQcount : Nat.card (Sylow 13 G) = 40 := by
    obtain ⟨hQ, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 160) hG (by decide)
    have hd : Nat.card (Sylow 13 G) ∣ 160 := hi ▸ Q.card_dvd_index
    have hm := card_sylow_modEq_one 13 G
    have hch : ∀ d ∈ (160 : ℕ).divisors, d ≡ 1 [MOD 13] → d = 1 ∨ d = 40 := by decide +kernel
    exact (hch _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hm).resolve_left
      (order1040_sylow_count_ne_one Q hQ (order1040_sylow_proper Q (by rw [hQ, hG]; decide)))
  have hQnorm (R : Sylow 13 G) : Nat.card (normalizer (R : Set G)) = 52 := by
    have hi := (normalizer (R : Set G)).card_mul_index
    rw [← R.card_eq_index_normalizer, hQcount, hG] at hi
    omega
  let N := normalizer (P : Set G)
  let f := P.toSubgroup.normalizerMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hA : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, hP]; decide
  have hd : Nat.card (Sylow 5 G) ∣ 416 := hidx ▸ P.card_dvd_index
  have hch : ∀ d ∈ (416 : ℕ).divisors, d ≡ 1 [MOD 5] →
      d = 1 ∨ d = 16 ∨ d = 26 ∨ d = 416 := by decide +kernel
  rcases hch _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 5 G)
    with h | h | h | h
  · exact (order1040_sylow_count_ne_one P hP hproper h).elim
  · exfalso
    have hN : Nat.card N = 130 := by
      have hh := N.card_mul_index
      rw [← P.card_eq_index_normalizer, h, hG] at hh
      omega
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 13 (by rw [hN]; decide)
    have hfx : f x = 1 := by
      apply orderOf_eq_one_iff.mp
      exact Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 13 4)
        (hx ▸ orderOf_map_dvd f x) (hA ▸ orderOf_dvd_natCard (f x))
    have hxC : (x : G) ∈ centralizer (P : Set G) := by
      have hk : x ∈ P.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hfx
      rwa [Subgroup.normalizerMonoidHom_ker] at hk
    let R : Sylow 13 G := Sylow.ofCard (zpowers (x : G)) (by
      rw [Nat.card_zpowers, orderOf_coe, hx, hG]; decide +kernel)
    have hPR : P.toSubgroup ≤ centralizer (R : Set G) := by
      change P.toSubgroup ≤ centralizer (zpowers (x : G) : Set G)
      rw [zpowers_eq_closure, centralizer_closure]
      exact (sylow_le_involution_centralizer_iff P (x : G)).mpr hxC
    have hdiv := card_dvd_of_le (hPR.trans (centralizer_le_normalizer _))
    rw [hP, hQnorm R] at hdiv
    exact (by decide : ¬ 5 ∣ 52) hdiv
  · exact h
  · exfalso
    have hN : Nat.card N = 5 := by
      have hh := N.card_mul_index
      rw [← P.card_eq_index_normalizer, h, hG] at hh
      omega
    have hEq : P.toSubgroup = N := eq_of_le_of_card_ge P.toSubgroup.le_normalizer
      (by rw [hN, hP]; decide)
    apply order1040_sylow_normalizer_not_le_centralizer P hP hproper
    change N ≤ centralizer (P : Set G)
    rw [← hEq]
    exact le_centralizer_iff_isMulCommutative.mpr (inferInstance : IsCyclic P).isMulCommutative

theorem order2080_fixed_sylow_five_of_centralizes [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 2080) (P : Sylow 5 G) {t : G} (ht : orderOf t = 2)
    (htP : t ∈ centralizer (P : Set G)) : Nat.card (fixedBy (Sylow 5 G) t) = 6 := by
  classical
  let X := Sylow 5 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hP : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  have hn := order2080_card_sylow_five hG
  have hne : t ≠ 1 := fun he => by simp [he] at ht
  have hlt := order1040_simple_fixedBy_sylow_lt hne (hn.symm ▸ (by decide : 1 < 26))
  have hm := card_fixedBy_sylow_modEq_one_of_centralizes P hP htP
  have hsq : f t ^ 2 = 1 := by rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have h4 : Nat.card (fixedBy (Sylow 5 G) t) ≡ Nat.card (Sylow 5 G) [MOD 4] := by
    change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using card_fixedPoints_modEq_four_of_sign_eq_one
      (f t) hsq (sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f t)
  rw [hn] at hlt h4
  change Nat.card (fixedBy (Sylow 5 G) t) % 5 = 1 % 5 at hm
  change Nat.card (fixedBy (Sylow 5 G) t) % 4 = 26 % 4 at h4
  omega

theorem order2080_centralized_sylow_five_unique [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 2080) {t : G} (ht : orderOf t = 2) (P Q : Sylow 5 G)
    (htP : t ∈ centralizer (P : Set G)) (htQ : t ∈ centralizer (Q : Set G)) : P = Q := by
  let C := centralizer ({t} : Set G)
  have hPC : P.toSubgroup ≤ C := (sylow_le_involution_centralizer_iff P t).mpr htP
  have hQC : Q.toSubgroup ≤ C := (sylow_le_involution_centralizer_iff Q t).mpr htQ
  have hcard : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  have hPCcard : Nat.card (P.subtype hPC) = 5 :=
    (Nat.card_congr (subgroupOfEquivOfLe hPC).toEquiv).trans hcard
  have hR (R : Sylow 5 C) : Nat.card R = 5 :=
    (R.card_eq_multiplicity.trans (P.subtype hPC).card_eq_multiplicity.symm).trans hPCcard
  let image (R : Sylow 5 C) : Sylow 5 G := Sylow.ofCard (R.toSubgroup.map C.subtype) (by
    rw [card_map_of_injective C.subtype_injective, hR R, hG]; decide +kernel)
  let toFixed (R : Sylow 5 C) : fixedBy (Sylow 5 G) t :=
    ⟨image R, mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr
      (centralizer_le_normalizer _ ((sylow_le_involution_centralizer_iff (image R) t).mp
        (map_subtype_le _))))⟩
  have hi : Function.Injective toFixed := by
    intro R S he
    apply Sylow.ext
    apply Subgroup.map_injective C.subtype_injective
    exact congrArg (fun Y : fixedBy (Sylow 5 G) t => Y.val.toSubgroup) he
  have hle := Nat.card_le_card_of_injective toFixed hi
  rw [order2080_fixed_sylow_five_of_centralizes hG P ht htP] at hle
  have hm := card_sylow_modEq_one 5 C
  change Nat.card (Sylow 5 C) % 5 = 1 % 5 at hm
  have hd : Nat.card (Sylow 5 C) ∣ 2080 := hG ▸
    (((P.subtype hPC).card_dvd_index.trans (P.subtype hPC).toSubgroup.index_dvd_card).trans
      C.card_subgroup_dvd_card)
  have hone : Nat.card (Sylow 5 C) = 1 := by
    have he : Nat.card (Sylow 5 C) = 1 ∨ Nat.card (Sylow 5 C) = 6 := by omega
    exact he.resolve_right (fun he => (by decide : ¬ 6 ∣ 2080) (he ▸ hd))
  let : Subsingleton (Sylow 5 C) := Finite.card_le_one_iff_subsingleton.mp hone.le
  exact Sylow.subtype_injective (Subsingleton.elim (P.subtype hPC) (Q.subtype hQC))

end Erdos1160

/-- info: 'Erdos1160.order2080_centralized_sylow_five_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2080_centralized_sylow_five_unique
