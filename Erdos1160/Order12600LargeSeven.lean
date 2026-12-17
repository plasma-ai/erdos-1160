module

public import Erdos1160.TrivialIntersectionSylowInverter
public import Erdos1160.PrimeSylowCentralizerDivisibility
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order2464And3432Solvable
import Mathlib.GroupTheory.FixedPointFree

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order12600

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem central_involution (G : FiniteGrp.{0}) (hG : Nat.card G = 12600)
    (h7 : Nat.card (Sylow 7 G) = 225) :
    ∃ (Q : Sylow 7 G) (t : G), orderOf t = 2 ∧ t ∈ centralizer (Q : Set G) ∧
      56 ∣ Nat.card (centralizer ({t} : Set G)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let S : Sylow 2 G := default
  have hS : Nat.card S = 8 := (sylow_card_index_of_card_eq_prime_pow_mul S (a := 3) (k := 1575) hG (by decide)).1
  obtain ⟨Q,hfix⟩ := S.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 7 G) (h7 ▸ (by decide : ¬ 2 ∣ 225))
  have hQ : Nat.card Q = 7 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 1800) hG (by decide)).1
  have hSN : S.toSubgroup ≤ normalizer (Q : Set G) := fun _ hs =>
    Sylow.smul_eq_iff_mem_normalizer.mp (hfix (⟨_,hs⟩ : S))
  let f := Q.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion hSN)
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  have hAut : Nat.card (MulAut Q) = 6 := by rw [IsCyclic.card_mulAut,hQ]; decide
  have hk : f.ker ≠ ⊥ := by
    intro he
    have hh := Nat.card_le_card_of_injective f (f.ker_eq_bot_iff.mp he)
    rw [hS,hAut] at hh
    omega
  let L := f.ker ⊓ center S
  let : Group.IsNilpotent S := S.isPGroup'.isNilpotent
  have hL : L ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hk
  have hd := (S.isPGroup'.to_subgroup L).card_eq_or_dvd.resolve_left (fun he => hL (L.eq_bot_of_card_eq he))
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := L) 2 hd
  let t : G := ((v : S) : G)
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe (v : S)).trans ((Subgroup.orderOf_coe v).trans hv)
  have hmem : Subgroup.inclusion hSN (v : S) ∈ Q.toSubgroup.normalizerMonoidHom.ker := v.property.1
  rw [normalizerMonoidHom_ker] at hmem
  have hQC : Q.toSubgroup ≤ centralizer ({t} : Set G) := fun z hz =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hmem z hz)
  have hSC : S.toSubgroup ≤ centralizer ({t} : Set G) := fun z hz =>
    mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mem_center_iff.mp v.property.2 (⟨z,hz⟩ : S)))
  exact ⟨Q,t,ht,hmem,(by decide : Nat.Coprime 8 7).mul_dvd_of_dvd_of_dvd
    (hS ▸ card_dvd_of_le hSC) (hQ ▸ card_dvd_of_le hQC)⟩

private theorem five_in_centralizer (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 12600)
    (h5 : Nat.card (Sylow 5 G) = 126)
    (hti : ∀ {P Q : Sylow 5 G} {x : G}, x ≠ 1 → x ∈ P → x ∈ Q → P = Q)
    (Q : Sylow 7 G) (t : G) (ht : orderOf t = 2) (htQ : t ∈ centralizer (Q : Set G)) :
    5 ∣ Nat.card (centralizer ({t} : Set G)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hQ : Nat.card Q = 7 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 1800) hG (by decide)).1
  have hd := dvd_card_fixedBy_of_centralizing_prime_sylow Q hQ t htQ (q := 5) (fun R => by
    have hh := (normalizer (R : Set G)).card_mul_index
    rw [← R.card_eq_index_normalizer,h5,hG] at hh
    omega)
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hm := simple_involution_card_fixedBy_modEq_four (X := Sylow 5 G) (by rw [hG]; decide) hsq
  change Nat.card (fixedBy (Sylow 5 G) t) % 4 = Nat.card (Sylow 5 G) % 4 at hm
  rw [h5] at hm
  obtain ⟨⟨P,hPf⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (fixedBy (Sylow 5 G) t) by omega)).1
  have hP : Nat.card P = 25 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 504) hG (by decide)).1
  let v : normalizer (P : Set G) := ⟨t,Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hPf)⟩
  let a := P.toSubgroup.normalizerMonoidHom v
  have hv2 : v * v = 1 := Subtype.ext (by change t * t = 1; exact (pow_two t).symm.trans hsq)
  have ha : Function.Involutive a := by
    intro x
    change (a * a) x = x
    rw [show a * a = 1 by rw [← map_mul,hv2,map_one]]
    rfl
  by_cases hfix : MonoidHom.FixedPointFree a
  · have hinv : InvertsSubgroup t P := fun x hx => congrArg Subtype.val (congrFun (hfix.coe_eq_inv_of_involutive ha) (⟨x,hx⟩ : P))
    have ho := sylow_card_eq_one_add_mul_orbits_of_ti P (by
      intro R hne
      apply eq_bot_iff.mpr
      intro x hx
      exact mem_bot.mpr (by by_contra h; exact hne (hti h hx.2 hx.1)))
    rw [hP,h5] at ho
    have hu := sylow_inverter_fixed_points_le_orbits P (hP ▸ (by decide : Odd 25)) hinv
    omega
  · change ¬ ∀ x : P, a x = x → x = 1 at hfix
    push Not at hfix
    obtain ⟨x,hx,hx1⟩ := hfix
    have he : t * (x : G) * t⁻¹ = x := congrArg Subtype.val hx
    have hc : (x : G) ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp he).symm
    have hr : orderOf x ∣ 25 := hP ▸ orderOf_dvd_natCard x
    have hx5 : 5 ∣ orderOf x := by
      have hh : ∀ k ∈ (25 : ℕ).divisors, k ≠ 1 → 5 ∣ k := by decide
      exact hh _ (Nat.mem_divisors.mpr ⟨hr,by decide⟩) (fun h => hx1 (orderOf_eq_one_iff.mp h))
    exact hx5.trans ((Subgroup.orderOf_coe x) ▸ (centralizer ({t} : Set G)).orderOf_dvd_natCard hc)

theorem small_index_of_large_seven (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 12600)
    (h5 : Nat.card (Sylow 5 G) = 126) (h7 : Nat.card (Sylow 7 G) = 225)
    (hti : ∀ {P Q : Sylow 5 G} {x : G}, x ≠ 1 → x ∈ P → x ∈ Q → P = Q) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 15 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨Q,t,ht,htQ,h56⟩ := central_involution G hG h7
  let C := centralizer ({t} : Set G)
  have h280 : 280 ∣ Nat.card C := (by decide : Nat.Coprime 56 5).mul_dvd_of_dvd_of_dvd h56
    (five_in_centralizer G hG h5 hti Q t ht htQ)
  have hCtop : C ≠ ⊤ := by
    intro he
    have hz : t ∈ center G := mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (he ▸ Subgroup.mem_top g : g ∈ C)
    let K := zpowers t
    let : K.Normal := normal_of_le_center (zpowers_le.mpr hz)
    have hK : Nat.card K = 2 := (Nat.card_zpowers t).trans ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | hb
    · rw [hb,card_bot] at hK; contradiction
    · rw [hb,card_top,hG] at hK; contradiction
  refine ⟨C,hCtop,?_⟩
  by_contra! hlarge
  have hi : 42 < C.index := by
    obtain ⟨a,ha⟩ := h280
    have hh := C.card_mul_index.trans hG
    rw [ha,Nat.mul_assoc] at hh
    have hd : C.index ∣ 45 := ⟨a,by rw [Nat.mul_comm]; omega⟩
    have he : ∀ i ∈ (45 : ℕ).divisors, 15 < i → 42 < i := by decide
    exact he _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hlarge
  have hC : Nat.card C = 280 := by
    have hh := C.card_mul_index.trans hG
    have hk := (Nat.mul_le_mul_right C.index (Nat.le_of_dvd Nat.card_pos h280)).trans_eq hh
    obtain ⟨a,ha⟩ := h280
    have ha1 : a ≤ 1 := by
      by_contra! h
      have hr := Nat.mul_le_mul (show 560 ≤ Nat.card C by omega) (show 43 ≤ C.index by omega)
      omega
    have hp : 0 < Nat.card C := Nat.card_pos
    omega
  let A : Sylow 5 C := default
  have hA : Nat.card A = 5 ∧ A.index = 56 := sylow_card_index_of_card_eq_prime_pow_mul A (a := 1) hC (by decide)
  let tc : C := ⟨t,mem_centralizer_singleton_iff.mpr rfl⟩
  have htN : tc ∈ normalizer (A : Set C) := centralizer_le_normalizer _ (mem_centralizer_iff.mpr (fun z _ =>
    Subtype.ext (mem_centralizer_singleton_iff.mp z.property)))
  have h2N := (normalizer (A : Set C)).orderOf_dvd_natCard htN
  rw [← Subgroup.orderOf_coe tc,show (tc : G) = t from rfl,ht] at h2N
  have h5N := hA.1 ▸ card_dvd_of_le A.le_normalizer
  have hN10 : 10 ∣ Nat.card (normalizer (A : Set C)) :=
    (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2N h5N
  have h1 : Nat.card (Sylow 5 C) = 1 := by
    have hh := (normalizer (A : Set C)).card_mul_index
    rw [← A.card_eq_index_normalizer,hC] at hh
    have hbound := (Nat.mul_le_mul_right (Nat.card (Sylow 5 C)) (Nat.le_of_dvd Nat.card_pos hN10)).trans_eq hh
    have he : ∀ r ∈ (56 : ℕ).divisors, r ≤ 28 → r ≡ 1 [MOD 5] → r = 1 := by decide
    exact he _ (Nat.mem_divisors.mpr ⟨hA.2 ▸ A.card_dvd_index,by decide⟩) (by omega) (card_sylow_modEq_one 5 C)
  let : Subsingleton (Sylow 5 C) := Finite.card_le_one_iff_subsingleton.mp h1.le
  let : A.toSubgroup.Normal := A.normal_of_subsingleton
  let U := A.toSubgroup.map C.subtype
  obtain ⟨P,hUP⟩ := (A.isPGroup'.map C.subtype).exists_le_sylow
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := A) 5 (by rw [hA.1])
  let y : G := ((x : C) : G)
  have hyP : y ∈ P := hUP ⟨x.val,x.property,rfl⟩
  have hy : orderOf y = 5 := (Subgroup.orderOf_coe (x : C)).trans ((Subgroup.orderOf_coe x).trans hx)
  have hCN : C ≤ normalizer (P : Set G) := by
    intro g hg
    let gc : C := ⟨g,hg⟩
    have hmem := A.toSubgroup.normalizer_eq_top_iff.mpr (inferInstance : A.toSubgroup.Normal)
    have hn : gc ∈ normalizer (A : Set C) := hmem ▸ mem_top gc
    have hcon : g * y * g⁻¹ ∈ P := hUP ⟨gc * x.val * gc⁻¹,(mem_normalizer_iff.mp hn x.val).mp x.property,rfl⟩
    have hcon' : g * y * g⁻¹ ∈ (g • P : Sylow 5 G) := by
      change g * y * g⁻¹ ∈ ((g • P : Sylow 5 G) : Set G)
      rw [Sylow.coe_smul]
      exact Set.smul_mem_smul_set hyP
    have hne : g * y * g⁻¹ ≠ 1 := by
      intro he
      have hy1 : y = 1 := (MulAut.conj g).injective (he.trans (map_one (MulAut.conj g)).symm)
      rw [hy1,orderOf_one] at hy
      contradiction
    exact Sylow.smul_eq_iff_mem_normalizer.mp (hti hne hcon' hcon)
  have hN := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer,h5,hG] at hN
  have hh := card_le_of_le hCN
  rw [hC] at hh
  omega

end Erdos1160.Order12600

/-- info: 'Erdos1160.Order12600.small_index_of_large_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12600.small_index_of_large_seven
