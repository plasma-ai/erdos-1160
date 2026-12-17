module

public import Erdos1160.Order29120FixedNormalizer
public import Erdos1160.Order29120FourNormalizer
public import Erdos1160.PrimeDihedralLifts
import Mathlib.GroupTheory.GroupAction.FixedPoints

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.SeedFifteen

variable {G : Type} [Group G] [Finite G]

private theorem rotation_no_binary : ∀ b : DihedralGroup 7,
    b * (.r 1) = (.r 1) * b → b^8 = 1 → b = 1 := by decide

private theorem rotation_reflection_generate (E : Subgroup (DihedralGroup 7))
    (hr : DihedralGroup.r 1 ∈ E) (hs : DihedralGroup.sr 0 ∈ E) : E = ⊤ := by
  have h : ∀ x : DihedralGroup 7, ∃ i : Fin 7,
      x = (DihedralGroup.r 1)^i.val ∨ x = DihedralGroup.sr 0 * (DihedralGroup.r 1)^i.val := by decide
  apply top_le_iff.mp
  intro x _
  obtain ⟨i, h | h⟩ := h x
  · exact h ▸ E.pow_mem hr _
  · exact h ▸ E.mul_mem hs (E.pow_mem hr _)

private theorem fixed_four_of_rotation (R : Subgroup G) (r : G)
    (hrN : r ∈ normalizer (R : Set G)) (hr7 : r^7 = 1) (hR : Nat.card R = 32)
    (hC : Nat.card (centralizer ({r} : Set G)) = 7 ∨ Nat.card (centralizer ({r} : Set G)) = 56) :
    let U := R ⊓ centralizer ({r} : Set G)
    Nat.card U = 4 ∧ R ≤ normalizer (U : Set G) ∧ Nat.card (centralizer ({r} : Set G)) = 56 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let U := R ⊓ centralizer ({r} : Set G)
  let a := R.normalizerMonoidHom ⟨r,hrN⟩
  let A := zpowers a
  let F := FixedPoints.subgroup A R
  have ha : a^7 = 1 := by
    change (R.normalizerMonoidHom ⟨r,hrN⟩)^7 = 1
    rw [← map_pow, show (⟨r,hrN⟩ : normalizer (R : Set G))^7 = 1 from Subtype.ext hr7, map_one]
  have hA : IsPGroup 7 A := by
    by_cases ht : a = 1
    · apply IsPGroup.of_card (n := 0)
      rw [show Nat.card A = orderOf a from Nat.card_zpowers a,ht,orderOf_one,pow_zero]
    · apply IsPGroup.of_card (n := 1)
      rw [show Nat.card A = orderOf a from Nat.card_zpowers a,orderOf_eq_prime ha ht,pow_one]
  have he : F = U.subgroupOf R := by
    ext x
    constructor
    · intro hx
      have hf := congrArg (fun z : R => (z : G)) (hx (⟨a,mem_zpowers a⟩ : A))
      change r * (x : G) * r⁻¹ = x at hf
      exact ⟨x.property,mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hf).symm⟩
    · intro hx b
      have hc := mem_centralizer_singleton_iff.mp hx.2
      have hf : x ∈ fixedBy R a := by
        apply Subtype.ext
        change r * (x : G) * r⁻¹ = x
        exact mul_inv_eq_iff_eq_mul.mpr hc.symm
      obtain ⟨j,hj⟩ := mem_zpowers_iff.mp b.property
      change (b : MulAut R) • x = x
      rw [← hj]
      exact mem_fixedBy_zpow hf j
  have hcF : Nat.card F = Nat.card U := by
    rw [he]
    exact Nat.card_congr (subgroupOfEquivOfLe (show U ≤ R from inf_le_left)).toEquiv
  have hm := hA.card_modEq_card_fixedPoints R
  change Nat.card R ≡ Nat.card F [MOD 7] at hm
  rw [hR,hcF] at hm
  have hUR : Nat.card U ∣ 32 := hR ▸ card_dvd_of_le (show U ≤ R from inf_le_left)
  have hUC := card_dvd_of_le (show U ≤ centralizer ({r} : Set G) from inf_le_right)
  have hnum : Nat.card U = 4 ∧ Nat.card (centralizer ({r} : Set G)) = 56 := by
    have ht : ∀ d ∈ (32 : ℕ).divisors, 32 ≡ d [MOD 7] → (d ∣ 7 → False) ∧ (d ∣ 56 → d = 4) := by decide
    have ht' := ht _ (Nat.mem_divisors.mpr ⟨hUR,by decide⟩) hm
    rcases hC with h | h
    · exact (ht'.1 (h ▸ hUC)).elim
    · exact ⟨ht'.2 (h ▸ hUC),h⟩
  have hn := normal_fixed_four_of_card_thirty_two hR A hA (hcF.trans hnum.1)
  change F.Normal at hn
  rw [he] at hn
  exact ⟨hnum.1,(normal_subgroupOf_iff_le_normalizer (show U ≤ R from inf_le_left)).mp hn,hnum.2⟩

theorem order29120_involution_centralizer_of_dihedral_seven
    (hG : Nat.card G = 29120)
    (h7 : ∀ P : Sylow 7 G, Nat.card (centralizer (P : Set G)) = 7 ∨
      Nat.card (centralizer (P : Set G)) = 56)
    (h13 : ∀ P : Sylow 13 G, Nat.card (centralizer (P : Set G)) = 13)
    (R : Subgroup G) (hR : Nat.card R = 32)
    (hH : Nat.card (normalizer (R : Set G)) = 448)
    (hd : Nonempty (((normalizer (R : Set G)) ⧸ (R.subgroupOf (normalizer (R : Set G)))) ≃*
      DihedralGroup 7)) :
    ∃ z : G, orderOf z = 2 ∧ Nat.card (centralizer ({z} : Set G)) = 2240 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let H := normalizer (R : Set G)
  let K := R.subgroupOf H
  let e := hd.some
  let π : H →* DihedralGroup 7 := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have hπ : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective K)
  have hker : π.ker = K := by
    ext x
    change e (QuotientGroup.mk' K x) = 1 ↔ x ∈ K
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff _
  obtain ⟨r,s,hr,hs,hr7,hsr⟩ := prime_dihedral_lifts (a := 6) (by decide : 7 ≠ 2) π hπ hH
  let v : G := r
  let S := zpowers v
  have hv7 : v^7 = 1 := congrArg H.subtype hr7
  have hvne : v ≠ 1 := by
    intro h
    have h' : r = 1 := Subtype.ext h
    have he' := hr
    rw [h', map_one] at he'
    exact (by decide : (1 : DihedralGroup 7) ≠ .r 1) he'
  have hS : Nat.card S = 7 := (Nat.card_zpowers v).trans (orderOf_eq_prime hv7 hvne)
  obtain ⟨P,hSP⟩ := (IsPGroup.of_card (p := 7) (n := 1) hS).exists_le_sylow
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 4160) hG (by decide)).1
  have hPS : S = P.toSubgroup := eq_of_le_of_card_ge hSP (hP.trans hS.symm).le
  let C := centralizer ({v} : Set G)
  have hSC : centralizer (S : Set G) = C := by
    change centralizer ((zpowers v : Subgroup G) : Set G) = _
    rw [zpowers_eq_closure,centralizer_closure]
  have hC : Nat.card C = 7 ∨ Nat.card C = 56 := by
    have hh := h7 P
    change Nat.card (centralizer (P.toSubgroup : Set G)) = 7 ∨
      Nat.card (centralizer (P.toSubgroup : Set G)) = 56 at hh
    rwa [← hPS,hSC] at hh
  let U := R ⊓ C
  obtain ⟨hU,hRU,h56⟩ := fixed_four_of_rotation R v r.property hv7 hR hC
  change Nat.card U = 4 at hU
  change R ≤ normalizer (U : Set G) at hRU
  change Nat.card C = 56 at h56
  let N := normalizer (U : Set G)
  have hNS : normalizer (S : Set G) ≤ normalizer (C : Set G) := by
    rw [← hSC]
    exact (normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer (S : Set G))).mp inferInstance
  have hrN : (r : G) ∈ N := inf_normalizer_le_normalizer_inf
    ⟨r.property,hNS (S.le_normalizer (mem_zpowers v))⟩
  have hsS : (s : G) ∈ normalizer (S : Set G) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    change (zpowers v).map (MulAut.conj (s : G)).toMonoidHom = zpowers v
    rw [MonoidHom.map_zpowers]
    change zpowers (MulAut.conj (s : G) v) = zpowers v
    rw [show MulAut.conj (s : G) v = v⁻¹ from congrArg H.subtype hsr,zpowers_inv]
  have hsN : (s : G) ∈ N := inf_normalizer_le_normalizer_inf ⟨s.property,hNS hsS⟩
  let W := N.subgroupOf H
  have hKW : π.ker ≤ W := by
    rw [hker]
    exact fun x hx => hRU hx
  have hW : W.map π = ⊤ := rotation_reflection_generate _
    (hr ▸ mem_map_of_mem π (show r ∈ W from hrN))
    (hs ▸ mem_map_of_mem π (show s ∈ W from hsN))
  have hHN : H ≤ N := by
    apply subgroupOf_eq_top.mp
    change W = ⊤
    rw [← comap_map_eq_self hKW,hW,comap_top]
  let V := U.subgroupOf C
  have hUV : Nat.card V = 4 := (Nat.card_congr (subgroupOfEquivOfLe
    (show U ≤ C from inf_le_right)).toEquiv).trans hU
  obtain ⟨T,hVT⟩ := (IsPGroup.of_card (p := 2) (n := 2) hUV).exists_le_sylow
  have h8 : Nat.card T = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 7) h56 (by decide)).1
  let D := T.toSubgroup.map C.subtype
  have hD : Nat.card D = 8 := (card_map_of_injective C.subtype_injective).trans h8
  have hDC : D ≤ C := map_subtype_le _
  have hUD : U ≤ D := by
    intro x hx
    exact ⟨⟨x,hx.2⟩,hVT hx,rfl⟩
  have huI : (U.subgroupOf D).index = 2 := by
    have hh := (U.subgroupOf D).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe hUD).toEquiv,hU,hD] at hh
    omega
  have hDN : D ≤ N := (normal_subgroupOf_iff_le_normalizer hUD).mp (normal_of_index_eq_two huI)
  have hnot : ¬ D ≤ H := by
    intro hDH
    have hDU : D ≤ U := by
      intro x hx
      let y : H := ⟨x,hDH hx⟩
      have hc : Commute (π y) (DihedralGroup.r 1) := by
        rw [← hr]
        apply Commute.map
        apply Subtype.ext
        exact mem_centralizer_singleton_iff.mp (hDC hx)
      have hpow : (π y)^8 = 1 := by
        rw [← map_pow]
        have hb : (⟨x,hx⟩ : D)^8 = 1 := by rw [← hD]; exact pow_card_eq_one'
        have he' : y^8 = 1 := Subtype.ext (congrArg D.subtype hb)
        rw [he',map_one]
      have hy : y ∈ π.ker := rotation_no_binary _ hc.eq hpow
      rw [hker] at hy
      exact ⟨hy,hDC hx⟩
    have hle := card_le_of_le hDU
    rw [hD,hU] at hle
    omega
  apply large_four_normalizer_involution hG h13 U H hU hH
  exact lt_of_le_of_ne hHN (fun he => hnot (he ▸ hDN))

end Erdos1160.SeedFifteen
