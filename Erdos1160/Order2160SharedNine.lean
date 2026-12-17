module

public import Erdos1160.Order2160TernaryCentralizer
public import Mathlib.GroupTheory.Index
import all Erdos1160.Order2160Sylow
import Erdos1160.OrderOneHundredEightNormalKlein
import Erdos1160.OrderOneHundredEightSylow
import Mathlib.GroupTheory.Commutator.Basic

/-! # Compressing the order-2160 coset action to ten points -/

@[expose] public section

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem order2160_index_ten_of_larger (hG : Nat.card G = 2160)
    (H T : Subgroup G) (hH : H.index = 20) (hlt : H < T) (hcore : T.normalCore = ⊥) :
    T.index = 10 := by
  have hd : T.index ∣ 20 := hH ▸ Subgroup.index_dvd_of_le hlt.le
  have hcard := Subgroup.card_lt_of_lt hlt
  have hh := H.card_mul_index
  have ht := T.card_mul_index
  rw [hH, hG] at hh
  rw [hG] at ht
  have h₉ : 9 ≤ T.index := by
    by_contra! h
    have hf := card_core_quotient_dvd_factorial T
    rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hG] at hf
    exact (by decide : ¬ 2160 ∣ Nat.factorial 8) (hf.trans (Nat.factorial_dvd_factorial (by omega)))
  have h20 : T.index ≠ 20 := by intro h; rw [h] at ht; omega
  have htest : ∀ i : Fin 21, i.val ∣ 20 → 9 ≤ i.val → i.val ≠ 20 → i.val = 10 := by decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd h₉ h20

private theorem order2160_shared_lines (P R S : Subgroup G) (hP : Nat.card P = 27)
    (hR : Nat.card R = 9) (hS : Nat.card S = 9) (hr : R ≤ P) (hs : S ≤ P) (hne : R ≠ S) :
    Nat.card ↥(R ⊓ S) = 3 ∧ P ≤ centralizer ((R ⊓ S : Subgroup G) : Set G) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsp : R ⊔ S ≤ P := sup_le hr hs
  have hlt : R < R ⊔ S := lt_of_le_of_ne le_sup_left fun h => hne
    ((Subgroup.eq_of_le_of_card_ge (h.symm ▸ (le_sup_right : S ≤ R ⊔ S)) (hR.trans hS.symm).le).symm)
  have hd : Nat.card ↥(R ⊔ S) ∣ 27 := hP ▸ Subgroup.card_dvd_of_le hsp
  have h9 : 9 ∣ Nat.card ↥(R ⊔ S) := hR ▸ Subgroup.card_dvd_of_le (le_sup_left : R ≤ R ⊔ S)
  have hgt := (Subgroup.card_lt_of_lt hlt)
  rw [hR] at hgt
  have h27 : Nat.card ↥(R ⊔ S) = 27 := by
    have htest : ∀ i : Fin 28, i.val ∣ 27 → 9 < i.val → i.val = 27 := by decide +kernel
    exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hgt
  have hjoin : R ⊔ S = P := Subgroup.eq_of_le_of_card_ge hsp (hP.trans h27.symm).le
  let D := R ⊓ S
  have hridx := R.relIndex_mul_card P
  have hsidx := S.relIndex_mul_card P
  rw [inf_eq_left.mpr hr, hR, hP] at hridx
  rw [inf_eq_left.mpr hs, hS, hP] at hsidx
  have hidx := Subgroup.relIndex_inf_le (H := R) (K := S) (L := P)
  rw [show R.relIndex P = 3 by omega, show S.relIndex P = 3 by omega] at hidx
  have hDp : D ≤ P := inf_le_left.trans hr
  have hDprod := D.relIndex_mul_card P
  rw [inf_eq_left.mpr hDp, hP] at hDprod
  have hDlt : D < R := lt_of_le_of_ne inf_le_left fun h => hne
    (Subgroup.eq_of_le_of_card_ge (h.ge.trans inf_le_right) (hS.trans hR.symm).le)
  have hd9 : Nat.card D ∣ 9 := hR ▸ Subgroup.card_dvd_of_le hDlt.le
  have hdlt := (Subgroup.card_lt_of_lt hDlt).trans_eq hR
  have hp : Nat.card D ≠ 1 := by
    intro h
    rw [h, Nat.mul_one] at hDprod
    change D.relIndex P ≤ 3 * 3 at hidx
    omega
  have htest : ∀ d : Fin 9, d.val ∣ 9 → d.val ≠ 1 → d.val = 3 := by decide +kernel
  refine ⟨htest ⟨_, hdlt⟩ hd9 hp, ?_⟩
  let : IsMulCommutative R := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hR
  let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hS
  rw [← hjoin]
  exact sup_le (R.le_centralizer.trans (Subgroup.centralizer_le (show (D : Set G) ⊆ R from inf_le_left)))
    (S.le_centralizer.trans (Subgroup.centralizer_le (show (D : Set G) ⊆ S from inf_le_right)))

omit [Finite G] in
private theorem order2160_four_centralizes_nine (H : Subgroup G) (V R : Subgroup H)
    [V.Normal] [R.Normal] (hV : Nat.card V = 4) (hR : Nat.card R = 9) :
    V.map H.subtype ≤ centralizer (R.map H.subtype : Set G) := by
  have hd : Disjoint V R := Subgroup.disjoint_of_coprime_natCard (by rw [hV, hR]; decide)
  have hc : V ≤ centralizer (R : Set H) :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mp (Subgroup.commutator_eq_bot_of_disjoint hd)
  rintro _ ⟨x, hx, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨y, hy, rfl⟩
  exact congrArg H.subtype (Subgroup.mem_centralizer_iff.mp (hc hx) y hy)

private theorem order2160_compress (hG : Nat.card G = 2160)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥)
    (H : Subgroup G) (hH : H.index = 20) :
    ∃ T : Subgroup G, T.normalCore = ⊥ ∧ T.index = 10 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hvol := H.card_mul_index
  rw [hH, hG] at hvol
  have h108 : Nat.card H = 108 := by omega
  let U : Sylow 3 H := default
  have hu : Nat.card U = 27 := (sylow_card_index_of_card_eq_prime_pow_mul U
    (a := 3) (k := 4) h108 (by decide)).1
  let P := (U : Subgroup H).map H.subtype
  have hP : Nat.card P = 27 := (Subgroup.card_map_of_injective H.subtype_injective).trans hu
  let Q : Sylow 3 G := Sylow.ofCard P (by rw [hP, hG]; decide +kernel)
  let N := normalizer (P : Set G)
  obtain ⟨hcore, hlow⟩ := order2160_ternary_normalizer hG hrad P (Or.inr hP)
  have hd : N.index ∣ 80 := by
    change (normalizer (Q : Set G)).index ∣ 80
    rw [← Q.card_eq_index_normalizer]
    have h := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 3) (k := 80) hG (by decide)).2
    exact h ▸ Q.card_dvd_index
  have hm : N.index ≡ 1 [MOD 3] := Q.card_eq_index_normalizer ▸ card_sylow_modEq_one 3 G
  have hN := N.card_mul_index
  rw [hG] at hN
  have hN16 : N.index ≠ 16 := by
    intro h
    rw [h] at hN
    apply order2160_five_not_dvd_normalizer hG (order2160_radical_free_sylow_five_count hG hrad) P (Or.inr hP)
    change 5 ∣ Nat.card N
    rw [show Nat.card N = 135 by omega]
    decide
  have htest : ∀ i : Fin 81, i.val ∣ 80 → i.val ≡ 1 [MOD 3] → 9 ≤ i.val → i.val ≠ 16 →
      i.val = 10 ∨ i.val = 40 := by decide +kernel
  have hcase : N.index = 10 ∨ N.index = 40 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm hlow hN16
  rcases hcase with ht | ht
  · exact ⟨N, hcore, ht⟩
  rw [ht] at hN
  have h54 : Nat.card N = 54 := by omega
  have hNo (A : Subgroup H) (hAn : A.Normal) (ha : Nat.card A = 27) : False := by
    let W := A.map H.subtype
    have hw : Nat.card W = 27 := (Subgroup.card_map_of_injective H.subtype_injective).trans ha
    let T : Sylow 3 G := Sylow.ofCard W (by rw [hw, hG]; decide +kernel)
    have hn : (normalizer (W : Set G)).index = 40 := T.card_eq_index_normalizer.symm.trans (Q.card_eq_index_normalizer.trans ht)
    have hvol' := (normalizer (W : Set G)).card_mul_index
    rw [hn, hG] at hvol'
    let : A.Normal := hAn
    have hle : H ≤ normalizer (W : Set G) := by
      simpa only [A.normalizer_eq_top, Subgroup.map_top, Subgroup.range_subtype] using
        (Subgroup.le_normalizer_map (H := A) H.subtype)
    have := Subgroup.card_le_of_le hle
    omega
  obtain ⟨h4, f, _, hker, hku⟩ := order_one_hundred_eight_of_nonnormal_three h108 U (fun hn => hNo _ hn hu)
  let R := f.ker.map H.subtype
  have hR : Nat.card R = 9 := (Subgroup.card_map_of_injective H.subtype_injective).trans hker
  have hrP : R ≤ P := Subgroup.map_mono hku
  have hHR : H ≤ normalizer (R : Set G) := by
    simpa only [f.ker.normalizer_eq_top, Subgroup.map_top, Subgroup.range_subtype] using
      (Subgroup.le_normalizer_map (H := f.ker) H.subtype)
  obtain ⟨hRc, _⟩ := order2160_ternary_normalizer hG hrad R (Or.inl hR)
  by_cases hneR : H ≠ normalizer (R : Set G)
  · exact ⟨_, hRc, order2160_index_ten_of_larger hG H _ hH (lt_of_le_of_ne hHR hneR) hRc⟩
  have he : H = normalizer (R : Set G) := not_not.mp hneR
  obtain ⟨t, hto⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [h54]; decide)
  let x : G := t
  have hxN : x ∈ N := t.property
  have hx2 : x ^ 2 = 1 := (Subgroup.orderOf_coe t).trans hto ▸ pow_orderOf_eq_one x
  have hnx : x ∉ H := by
    intro hx
    let y : H := ⟨x, hx⟩
    have hy : y ∈ normalizer ((U : Subgroup H) : Set H) := by
      have hsub : P.subgroupOf H = U := by
        change ((U : Subgroup H).map H.subtype).comap H.subtype = _
        ext z
        constructor
        · rintro ⟨w, hw, hz⟩
          exact (H.subtype_injective hz) ▸ hw
        · exact fun hz => ⟨z, hz, rfl⟩
      rw [← hsub, ← Subgroup.subgroupOf_normalizer_eq (Subgroup.map_subtype_le _)]
      exact hxN
    let y' : normalizer ((U : Subgroup H) : Set H) := ⟨y, hy⟩
    have hn := (normalizer ((U : Subgroup H) : Set H)).card_mul_index
    have hindex : (normalizer ((U : Subgroup H) : Set H)).index = 4 :=
      U.card_eq_index_normalizer.symm.trans h4
    rw [hindex, h108] at hn
    have htwo : orderOf y' = 2 := (Subgroup.orderOf_coe y').symm.trans
      ((Subgroup.orderOf_coe y).symm.trans ((Subgroup.orderOf_coe t).trans hto))
    have hdiv := orderOf_dvd_natCard y'
    rw [htwo, show Nat.card (normalizer ((U : Subgroup H) : Set H)) = 27 by omega] at hdiv
    norm_num at hdiv
  let a := (MulAut.conj x).toMonoidHom
  let S := R.map a
  have hS : Nat.card S = 9 := (Subgroup.card_map_of_injective (MulAut.conj x).injective).trans hR
  have haP : P.map a = P := Subgroup.mem_normalizer_iff_map_conj_eq.mp hxN
  have hsP : S ≤ P := (Subgroup.map_mono hrP).trans_eq haP
  have hne : R ≠ S := fun hh => hnx (he.symm ▸ Subgroup.mem_normalizer_iff_map_conj_eq.mpr hh.symm)
  obtain ⟨hD, hPD⟩ := order2160_shared_lines P R S hP hR hS hrP hsP hne
  let D := R ⊓ S
  have hxD : x ∈ normalizer (D : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    have hSmap : S.map a = R := by
      change (R.map a).map a = R
      rw [Subgroup.map_map]
      have haa : a.comp a = MonoidHom.id G := by
        ext g
        change x * (x * g * x⁻¹) * x⁻¹ = g
        have hxx : x * x = 1 := by simpa only [pow_two] using hx2
        calc
          x * (x * g * x⁻¹) * x⁻¹ = (x * x) * g * (x * x)⁻¹ := by group
          _ = g := by simp [hxx]
      rw [haa, Subgroup.map_id]
    change (R ⊓ S).map a = R ⊓ S
    rw [Subgroup.map_inf _ _ _ (MulAut.conj x).injective, hSmap]
    exact inf_comm S R
  obtain ⟨V, hVn, hV, _⟩ := order_one_hundred_eight_normal_klein_of_nonnormal_three h108
    (fun ⟨A, hn, ha⟩ => hNo A hn ha)
  let : V.Normal := hVn
  let W := V.map H.subtype
  have hW : Nat.card W = 4 := (Subgroup.card_map_of_injective H.subtype_injective).trans hV
  have hwR := order2160_four_centralizes_nine H V f.ker hV hker
  have hWD : W ≤ centralizer (D : Set G) := hwR.trans (Subgroup.centralizer_le (show (D : Set G) ⊆ R from inf_le_left))
  have hjoin : W ⊔ P = H := by
    have hle : W ⊔ P ≤ H := sup_le (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _)
    have h₄ : 4 ∣ Nat.card ↥(W ⊔ P) := hW ▸ Subgroup.card_dvd_of_le (le_sup_left : W ≤ W ⊔ P)
    have h₂₇ : 27 ∣ Nat.card ↥(W ⊔ P) := hP ▸ Subgroup.card_dvd_of_le (le_sup_right : P ≤ W ⊔ P)
    have h108' : 108 ∣ Nat.card ↥(W ⊔ P) := Nat.lcm_dvd h₄ h₂₇
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [h108]; exact Nat.le_of_dvd Nat.card_pos h108')
  have hHN : H ≤ normalizer (D : Set G) :=
    hjoin ▸ (sup_le hWD hPD).trans (Subgroup.centralizer_le_normalizer _)
  have hlt : H < normalizer (D : Set G) := lt_of_le_of_ne hHN (fun hh => hnx (hh.symm ▸ hxD))
  have hcoreD := order2160_normalizer_three_core hG hrad D hD
  exact ⟨_, hcoreD, order2160_index_ten_of_larger hG H _ hH hlt hcoreD⟩

/-- Every radical-free group of order 2160 has a faithful transitive action on ten points. -/
theorem order2160_radical_free_index_ten (hG : Nat.card G = 2160)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) :
    ∃ T : Subgroup G, T.normalCore = ⊥ ∧ T.index = 10 := by
  obtain ⟨H, hc, h | h⟩ := order2160_radical_free_index_ten_or_twenty hG hrad
  · exact ⟨H, hc, h⟩
  · exact order2160_compress hG hrad H h

end Erdos1160
