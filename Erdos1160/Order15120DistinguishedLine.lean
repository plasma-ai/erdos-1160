module

public import Erdos1160.Order15120MarkedNormalizer
import all Erdos1160.Order7560SevenGenerator
import Erdos1160.PrimeSquareAutOrder

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order15120

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem distinguished_line (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15120)
    (hs : ¬ SmallAction G) (hc : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G) :
    ∃ L : Subgroup G, Nat.card L = 3 ∧ normalizer (L : Set G) = normalizer (P : Set G) ∧
      L ≤ centralizer (P : Set G) ∧
      ∀ D : Subgroup G, Nat.card D = 3 → D ≤ centralizer (P : Set G) → D = L := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  let J := C.subgroupOf N
  let f := P.toSubgroup.normalizerMonoidHom
  have hNi : N.index = 120 := P.card_eq_index_normalizer.symm.trans hc
  have hN : Nat.card N = 126 := by
    have h := N.card_mul_index.trans hG
    rw [hNi] at h
    omega
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2160) hG (by decide)).1
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hd : Nat.card f.range ∣ 6 := by
    have h : Nat.card (MulAut P) = 6 := by rw [IsCyclic.card_mulAut, hP]; decide
    exact h ▸ f.range.card_subgroup_dvd_card
  have hj := card_ker_mul_card_range f
  change Nat.card P.toSubgroup.normalizerMonoidHom.ker * Nat.card f.range = Nat.card N at hj
  rw [normalizerMonoidHom_ker, hN] at hj
  change Nat.card J * Nat.card f.range = 126 at hj
  have hJ : Nat.card J = 21 ∨ Nat.card J = 42 ∨ Nat.card J = 63 ∨ Nat.card J = 126 := by
    have hh := (by decide +kernel : ∀ r ∈ (6 : ℕ).divisors, r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 6)
      _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩)
    rcases hh with h | h | h | h <;> rw [h] at hj <;> omega
  let S : Sylow 3 J := default
  have hS : Nat.card S = 3 ∨ Nat.card S = 9 := by
    rw [S.card_eq_multiplicity]
    rcases hJ with h | h | h | h <;> rw [h] <;> decide +kernel
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  let zN : N := ⟨z, le_normalizer z.property⟩
  let zJ : J := ⟨zN, (le_centralizer (H := P.toSubgroup)) z.property⟩
  have hzJ : orderOf zJ = 7 := (orderOf_coe zJ).symm.trans
    ((orderOf_coe zN).symm.trans ((orderOf_coe z).trans hz))
  have hzZ : zJ ∈ center J := by
    refine mem_center_iff.mpr (fun a => ?_)
    apply Subtype.ext
    apply Subtype.ext
    exact (mem_centralizer_iff.mp a.property (z : G) z.property).symm
  let W := normalizer (S : Set J)
  have h7 : 7 ∣ Nat.card W := hzJ ▸ W.orderOf_dvd_natCard (Subgroup.center_le_normalizer _ hzZ)
  have hSn : Nat.card (Sylow 3 J) = 1 := by
    have h3 := card_dvd_of_le (show S.toSubgroup ≤ W from le_normalizer)
    have hW := W.card_mul_index
    change Nat.card W * (normalizer (S : Set J)).index = Nat.card J at hW
    rw [← S.card_eq_index_normalizer] at hW
    have hmod := card_sylow_modEq_one 3 J
    have htest : ∀ j ∈ (126 : ℕ).divisors, ∀ w ∈ j.divisors, 7 ∣ w →
        3 ^ j.factorization 3 ∣ w → j / w ≡ 1 [MOD 3] → j / w = 1 := by decide +kernel
    have hi : Nat.card J / Nat.card W = Nat.card (Sylow 3 J) := by
      rw [← hW, Nat.mul_div_cancel_left _ Nat.card_pos]
    have hpow : 3 ^ (Nat.card J).factorization 3 = Nat.card S := by
      rw [S.card_eq_multiplicity, Nat.factorization_def _ Nat.prime_three]
    apply hi ▸ htest _ (Nat.mem_divisors.mpr ⟨⟨_, hj.symm⟩, by decide⟩) _
      (Nat.mem_divisors.mpr ⟨W.card_subgroup_dvd_card, Nat.card_pos.ne'⟩) h7 (hpow ▸ h3) (hi.symm ▸ hmod)
  let : Subsingleton (Sylow 3 J) := Finite.card_le_one_iff_subsingleton.mp hSn.le
  let : S.toSubgroup.Normal := S.normal_of_subsingleton
  let : S.toSubgroup.Characteristic := Sylow.characteristic_of_normal S inferInstance
  let B := S.toSubgroup.map J.subtype
  let L := B.map N.subtype
  have hB : Nat.card B = Nat.card S := card_map_of_injective J.subtype_injective
  have hL : Nat.card L = Nat.card S := (card_map_of_injective N.subtype_injective).trans hB
  have hLC : L ≤ C := by
    rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
    exact x.property
  have hNL : N ≤ normalizer (L : Set G) := by
    have h := B.le_normalizer_map N.subtype
    rw [B.normalizer_eq_top, ← MonoidHom.range_eq_map, N.range_subtype] at h
    exact h
  have hnorm : normalizer (L : Set G) = N := by
    rcases eq_or_lt_of_le hNL with he | he
    · exact he.symm
    have ht := seven_normalizer_maximal G hG hs hc P _ he
    let : L.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with hb | hb
    · rw [hb, card_bot] at hL
      omega
    · rw [hb, card_top, hG] at hL
      omega
  have hcard : Nat.card S = 3 := by
    refine hS.resolve_right (fun h9 => ?_)
    have hBi : ¬3 ∣ B.index := by rw [index_eq_card_div, hN, hB, h9]; decide
    let Q := (IsPGroup.of_card (p := 3) (n := 2) (hB.trans h9)).toSylow hBi
    obtain ⟨x, hx, _, hgen⟩ := marked_generator G hG hs hc P Q
    change x ∈ normalizer (L : Set G) at hx
    rw [hnorm] at hx
    have ht : N = ⊤ := (sup_eq_left.mpr (zpowers_le.mpr hx)).symm.trans hgen
    rw [ht, index_top] at hNi
    contradiction
  refine ⟨L, hL.trans hcard, hnorm, hLC, ?_⟩
  intro D hD hDC
  apply eq_of_le_of_card_ge _ ((hL.trans hcard).trans hD.symm).le
  intro d hd
  let dN : N := ⟨d, centralizer_le_normalizer _ (hDC hd)⟩
  let dJ : J := ⟨dN, hDC hd⟩
  have ho : orderOf dJ ∣ 3 := by
    rw [← orderOf_coe dJ, ← orderOf_coe dN]
    exact hD ▸ D.orderOf_dvd_natCard hd
  have hp : (orderOf dJ).Coprime S.index := Nat.Coprime.coprime_dvd_left ho
    (Nat.prime_three.coprime_iff_not_dvd.mpr S.not_dvd_index)
  have hm := Order7560.mem_normal_of_order_coprime_index S.toSubgroup dJ hp
  exact ⟨dN, ⟨dJ, hm, rfl⟩, rfl⟩

end Erdos1160.Order15120
