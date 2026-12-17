module

public import Erdos1160.PrimeCentralizerComplement
public import Erdos1160.UniquePrime
import Erdos1160.External.Burnside.Burnside
import all Erdos1160.Order1980SylowEleven

/-!
# A conjugacy class of prime power size at order 25200

If the Sylow seven-normalizer has order 210 and the centralizer has
order 35 or 105, the normalizer preserves a subgroup of order five.
In the centralizer of a generator, the Sylow seven-normalizer has
order 105 or 210. The Sylow count forces the conjugacy class of the
generator to have size dividing sixteen.
-/

@[expose] public section

open Subgroup Finset Erdos1160.CharacterRows

namespace Erdos1160.Order25200

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem class_size : ∀ v ∈ (25200 : ℕ).divisors, 25 ∣ v →
    ∀ d ∈ (210 : ℕ).divisors, 105 ∣ d → d ∣ v → v / d ≡ 1 [MOD 7] →
      25200 / v ∣ 2 ^ 4 := by decide +kernel

omit [IsSimpleGroup G] in
private theorem local_normalizer (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hN : Nat.card (normalizer (P : Set G)) = 210) (R : Subgroup G) (hr : Nat.card R = 5)
    (hle : normalizer (P : Set G) ≤ normalizer (R : Set G))
    (z : G) (hz : zpowers z = R) :
    let C := centralizer ({z} : Set G)
    ∃ d ∈ (210 : ℕ).divisors, 105 ∣ d ∧ d ∣ Nat.card C ∧ Nat.card C / d ≡ 1 [MOD 7] := by
  classical
  let N := normalizer (P : Set G)
  let C := centralizer ({z} : Set G)
  have he : centralizer (R : Set G) = C := by
    rw [← hz, zpowers_eq_closure, centralizer_closure]
  have hPC : P.toSubgroup ≤ C := by
    rw [← he]
    exact le_centralizer_of_coprime_prime_normalizer R P.toSubgroup hr (le_normalizer.trans hle)
      (by rw [hP]; decide)
  have hRN : R ≤ N := by
    refine le_trans ?_ (centralizer_le_normalizer (P : Set G))
    intro x hx
    exact mem_centralizer_iff.mpr fun y hy =>
      (mem_centralizer_iff.mp (show y ∈ centralizer (R : Set G) from he ▸ hPC hy) x hx).symm
  have hRC : R ≤ C := by
    rw [← hz]
    exact zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hN]; decide)
  let H := zpowers x.val
  have hH : Nat.card H = 3 := (Nat.card_zpowers _).trans ((orderOf_coe x).trans hx)
  have hHN : H ≤ N := zpowers_le.mpr x.property
  have hHC : H ≤ C := by
    rw [← he]
    exact le_centralizer_of_coprime_prime_normalizer R H hr (hHN.trans hle) (by rw [hH]; decide)
  let Q := P.subtype hPC
  let M := normalizer (Q : Set C)
  have hM : M = N.subgroupOf C := (subgroupOf_normalizer_eq hPC).symm
  have common (D : Subgroup G) (hd : D ≤ C) (hd' : D ≤ N) : Nat.card D ∣ Nat.card M := by
    rw [← Nat.card_congr (subgroupOfEquivOfLe hd).toEquiv, hM]
    exact card_dvd_of_le (fun _ hx => hd' hx)
  have h3 : 3 ∣ Nat.card M := hH ▸ common H hHC hHN
  have h5 : 5 ∣ Nat.card M := hr ▸ common R hRC hRN
  have h7 : 7 ∣ Nat.card M := hP ▸ common P.toSubgroup hPC le_normalizer
  have hd : Nat.card M ∣ 210 := by
    have hm : Nat.card (M.map C.subtype) = Nat.card M := card_map_of_injective C.subtype_injective
    rw [← hN, ← hm]
    apply card_dvd_of_le
    rintro _ ⟨x, hx, rfl⟩
    rw [hM] at hx
    exact hx
  refine ⟨Nat.card M, Nat.mem_divisors.mpr ⟨hd, by decide⟩, Nat.lcm_dvd h3 (Nat.lcm_dvd h5 h7),
    M.card_subgroup_dvd_card, ?_⟩
  change Nat.card C / Nat.card M ≡ 1 [MOD 7]
  rw [← M.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos, ← Q.card_eq_index_normalizer]
  exact card_sylow_modEq_one 7 C

theorem five_centralizer (hG : Nat.card G = 25200) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hC : Nat.card (centralizer (P : Set G)) = 35 ∨ Nat.card (centralizer (P : Set G)) = 105)
    (hN : Nat.card (normalizer (P : Set G)) = 210) : False := by
  classical
  obtain ⟨K, _, hK, _, hNK⟩ :=
    prime_centralizer_complement P.toSubgroup hP P.not_dvd_index
  let N := normalizer (P : Set G)
  obtain ⟨R, hr, hle⟩ : ∃ R : Subgroup G, Nat.card R = 5 ∧ N ≤ normalizer (R : Set G) := by
    rcases hC with hc | hc
    · exact UniquePrime.normalized_subgroup (p := 5) (a := 1) N K
        (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (hK.symm.trans hc)) (by decide)
        (by decide) (fun g hg x hx _ => hNK g hg x hx)
    · exact UniquePrime.normalized_subgroup (p := 5) (a := 3) N K
        (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (hK.symm.trans hc)) (by decide)
        (by decide) (fun g hg x hx _ => hNK g hg x hx)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := R) 5 (hr.symm ▸ dvd_rfl)
  let z := a.val
  have hz : orderOf z = 5 := (orderOf_coe a).trans ha
  have hgen : zpowers z = R :=
    eq_of_le_of_card_ge (zpowers_le.mpr a.property) (by rw [Nat.card_zpowers, hz, hr])
  let C := centralizer ({z} : Set G)
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (show Nat.card R = 5 ^ 1 from hr)).exists_le_sylow
  have h25 : Nat.card Q = 25 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 1008) hG (by decide)).1
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) h25
  have hQC : Q.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val ((inferInstance : IsMulCommutative Q).is_comm.comm ⟨x, hx⟩
      ⟨z, hQ a.property⟩))
  obtain ⟨d, hd, hd', hdC, hmod⟩ := local_normalizer P hP hN R hr hle z hgen
  have hdiv : Nat.card C ∣ 25200 := hG ▸ C.card_subgroup_dvd_card
  have h := class_size _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩)
    (h25 ▸ card_dvd_of_le hQC) d hd hd' hdC hmod
  have he : Nat.card (ConjClasses.mk z).carrier * Nat.card C = 25200 :=
    (ConjClasses.nat_card_carrier_mul_card_centralizer z).trans hG
  rw [← he, Nat.mul_div_cancel _ Nat.card_pos] at h
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hab : ¬ IsMulCommutative G := fun h => by
    let : IsMulCommutative G := h
    exact hns inferInstance
  exact not_isSimpleGroup_of_conjClasses_card_eq_prime_pow hab Nat.prime_two
    (show z ≠ 1 by intro h; simp [h] at hz) hk

end Erdos1160.Order25200
