module

public import Erdos1160.Order4928OrderFour
import Erdos1160.OrderEight
import Erdos1160.SylowCore

/-! # No nonabelian simple group has order 4928 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order4928

local instance order4928SimplePrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance order4928SimplePrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem squares_central_eight {T : Type} [Group T] [Finite T] (hT : Nat.card T = 8)
    (x y : T) : y * x ^ 2 = x ^ 2 * y := by
  have transport {K : Type} [Group K] (e : T ≃* K) (h : ∀ a b : K, b * a ^ 2 = a ^ 2 * b) :
      y * x ^ 2 = x ^ 2 * y := e.injective (by simpa only [map_mul, map_pow] using h (e x) (e y))
  rcases order_eight_models T hT with h | h | h | h | h <;> obtain ⟨e⟩ := h
  · exact transport e fun _ _ => mul_comm _ _
  · exact transport e fun _ _ => mul_comm _ _
  · exact transport e fun _ _ => mul_comm _ _
  · exact transport e (by decide +kernel)
  · exact transport e (by decide +kernel)

private theorem sq_centralizes_eleven {G : Type} [Group G] [Finite G] (Q : Sylow 11 G)
    (hQ : Nat.card Q = 11) (g : G) (hg : orderOf g = 4)
    (hn : g ∈ normalizer (Q : Set G)) : g ^ 2 ∈ centralizer (Q : Set G) := by
  let b : normalizer (Q : Set G) := ⟨g, hn⟩
  let f := Q.toSubgroup.normalizerMonoidHom
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  have haut : Nat.card (MulAut Q) = 10 := by rw [IsCyclic.card_mulAut, hQ]; decide +kernel
  have h4 : orderOf (f b) ∣ 4 := by
    rw [← hg, Subgroup.orderOf_coe b]
    exact orderOf_map_dvd _ _
  have h10 : orderOf (f b) ∣ 10 := haut ▸ orderOf_dvd_natCard _
  have hd : orderOf (f b) ∣ 2 := Nat.dvd_gcd h4 h10
  have hm : b ^ 2 ∈ f.ker := by rw [MonoidHom.mem_ker, map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hd
  rw [show f.ker = _ from Q.toSubgroup.normalizerMonoidHom_ker] at hm
  exact hm

private theorem normalizer_sq_center {G : Type} [Group G] [Finite G] (P : Sylow 11 G)
    (hP : Nat.card P = 11) (hH : Nat.card (normalizer (P : Set G)) = 88)
    (g : normalizer (P : Set G)) (hg : orderOf g = 4) :
    normalizer (P : Set G) ≤ centralizer ({(g : G) ^ 2} : Set G) := by
  let H := normalizer (P : Set G)
  let D := centralizer ({g ^ 2} : Set H)
  let R := P.toSubgroup.subgroupOf H
  have hR : Nat.card R = 11 := (Nat.card_congr (subgroupOfEquivOfLe P.le_normalizer).toEquiv).trans hP
  have hcent := sq_centralizes_eleven P hP g ((Subgroup.orderOf_coe g).trans hg) g.property
  have hRD : R ≤ D := by
    intro x hx
    apply mem_centralizer_singleton_iff.mpr
    exact Subtype.ext (mem_centralizer_iff.mp hcent (x : G) hx)
  have hpg : IsPGroup 2 (zpowers g) := IsPGroup.of_card ((Nat.card_zpowers g).trans hg :
    Nat.card (zpowers g) = 2 ^ 2)
  obtain ⟨T, hT⟩ := hpg.exists_le_sylow
  have hTc : Nat.card T = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 11) hH (by decide)).1
  let b : T := ⟨g, hT (mem_zpowers g)⟩
  have hTD : (T : Subgroup H) ≤ D := by
    intro x hx
    apply mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (squares_central_eight hTc b ⟨x, hx⟩)
  have hd : 88 ∣ Nat.card D := (by decide : Nat.Coprime 8 11).mul_dvd_of_dvd_of_dvd
    (hTc ▸ Subgroup.card_dvd_of_le hTD) (hR ▸ Subgroup.card_dvd_of_le hRD)
  have he : D = ⊤ := eq_of_le_of_card_ge le_top
    (by rw [Subgroup.card_top, hH]; exact Nat.le_of_dvd Nat.card_pos hd)
  intro x hx
  have hx' : (⟨x, hx⟩ : H) ∈ D := he ▸ mem_top _
  exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hx'))

private theorem normalizer_maximal {G : Type} [Group G] [Finite G] (P : Sylow 11 G)
    (hG : Nat.card G = 4928) (hr : Nat.card (Sylow 11 G) = 56)
    (hN : Nat.card (normalizer (P : Set G)) = 88) : IsCoatom (normalizer (P : Set G)) := by
  let N := normalizer (P : Set G)
  have hNi : N.index = 56 := P.card_eq_index_normalizer.symm.trans hr
  change IsCoatom N
  refine ⟨fun h => (by rw [h, Subgroup.index_top] at hNi; contradiction), ?_⟩
  intro M hlt
  by_contra hproper
  have hNM : N ≤ M := hlt.le
  have hPM := P.le_normalizer.trans hNM
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = 88 := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNM).toEquiv, hN]
  have hprod := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hMprod := M.card_mul_index
  rw [hG, ← hprod, Nat.mul_assoc] at hMprod
  have hdi : Nat.card (Sylow 11 M) * M.index = 56 := by omega
  have hgt := card_lt_of_lt hlt
  rw [hN, ← hprod] at hgt
  have hi := one_lt_index_of_ne_top hproper
  have hc : ∀ r ∈ (56 : ℕ).divisors, r ≡ 1 [MOD 11] → r = 1 ∨ r = 56 := by decide
  rcases hc _ (Nat.mem_divisors.mpr ⟨⟨_, hdi.symm⟩, by decide⟩) (card_sylow_modEq_one 11 M) with h | h
  · omega
  · rw [h] at hdi; omega

theorem false_of_order4928_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4928) (hns : ¬ Group.IsSolvable G) : False := by
  let P : Sylow 11 G := default
  obtain ⟨hP, hr, hN⟩ := eleven_normalizer hG hns P
  obtain ⟨b, hb⟩ := exists_order_four hG hns P
  let g : G := b
  have hg : orderOf g = 4 := (Subgroup.orderOf_coe b).trans hb
  let C := centralizer ({g ^ 2} : Set G)
  let N := normalizer (P : Set G)
  have hNle : N ≤ C := normalizer_sq_center P hP hN b hb
  have hne : C ≠ ⊤ := by
    intro he
    have hc : g ^ 2 ∈ center G := centralizer_eq_top_iff_subset.mp he (Set.mem_singleton _)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with h | h
    · rw [h, mem_bot] at hc
      have hd := orderOf_dvd_iff_pow_eq_one.mpr hc
      rw [hg] at hd; exact (by decide : ¬ 4 ∣ 2) hd
    · apply hns
      apply (IsSimpleGroup.comm_iff_isSolvable (G := G)).mp
      intro x y
      exact mem_center_iff.mp (h ▸ (mem_top y) : y ∈ center G) x
  have hCN : C = N := (hNle.eq_of_not_lt fun h => hne ((normalizer_maximal P hG hr hN).2 C h)).symm
  let W := zpowers g
  have hpW : IsPGroup 2 W := IsPGroup.of_card ((Nat.card_zpowers g).trans hg : Nat.card W = 2 ^ 2)
  have hfix : P ∈ MulAction.fixedPoints W (Sylow 11 G) := by
    apply MulAction.mem_fixedPoints.mpr
    intro w
    exact Sylow.smul_eq_iff_mem_normalizer.mpr ((zpowers_le.mpr b.property) w.property)
  obtain ⟨Q, hQfix, hPQ⟩ := hpW.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (Sylow 11 G) (by rw [hr]; decide) hfix
  have hgQ : g ∈ normalizer (Q : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp
    (MulAction.mem_fixedPoints.mp hQfix (⟨g, mem_zpowers g⟩ : W))
  have hcQ := sq_centralizes_eleven Q (eleven_normalizer hG hns Q).1 g hg hgQ
  have hQN : (Q : Subgroup G) ≤ N := by
    rw [← hCN]
    intro x hx
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hcQ x hx)
  have hi := Q.isPGroup'.inf_normalizer_sylow P
  rw [inf_of_le_left hQN] at hi
  exact hPQ (Sylow.ext (Q.is_maximal' P.isPGroup' (hi.le.trans inf_le_right)))

end Erdos1160.Order4928

namespace Erdos1160

theorem gWith_order4928_nonabelian_simple_eq_zero :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 4928 = 0 := by
  have h : classesWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 4928 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G, ⟨hG, hs, hn⟩, _⟩
    let : IsSimpleGroup G := hs
    apply Order4928.false_of_order4928_simple hG
    intro hsol
    exact hn ⟨⟨(IsSimpleGroup.comm_iff_isSolvable (G := G)).mpr hsol⟩⟩
  change (classesWith _ _).ncard = 0
  rw [h, Set.ncard_empty]

end Erdos1160
