module

public import Erdos1160.EvenPrimeSuccessorSylowNormalizer
public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.IndexPrimeTwoGeneratorCount

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order15840

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem eleven (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    Nat.card P = 11 ∧ Nat.card (Sylow 11 G) = 144 ∧ Nat.card (normalizer (P : Set G)) = 110 := by
  obtain ⟨hp,hn,hd,hc⟩ := actual_incidence_conditions 5 (by decide : 2 < 15840) hG
    (by decide : 15840 = 11 * 1440) (by decide) hns P
  have hr := (by decide +kernel : ∀ s ∈ (1440 : ℕ).divisors, primeSylowIncidenceConditions 5 15840 11 s → s = 144) _ hd hc
  exact ⟨hp,hr,hn.trans (hr ▸ rfl)⟩

theorem five (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (Q : Sylow 5 G) :
    Nat.card Q = 5 ∧ (Nat.card (Sylow 5 G) = 66 ∨ Nat.card (Sylow 5 G) = 176 ∨ Nat.card (Sylow 5 G) = 396) ∧
      Nat.card (normalizer (Q : Set G)) = 15840 / Nat.card (Sylow 5 G) := by
  have h11 (P : Sylow 11 G) := actual_incidence_conditions 5 (by decide : 2 < 15840) hG
    (by decide : 15840 = 11 * 1440) (by decide) hns P
  obtain ⟨hp,hn,hd,hc⟩ := actual_incidence_conditions 5 (by decide : 2 < 15840) hG
    (by decide : 15840 = 5 * 3168) (by decide) hns Q
  have hlink := linkedSylowIncidence_of_actual (fun P => (h11 P).1) (fun P => (h11 P).2.1) Q hp hn
  rw [(eleven hG hns default).2.1] at hlink
  have ht : ∀ s ∈ (3168 : ℕ).divisors, primeSylowIncidenceConditions 5 15840 5 s →
      linkedSylowIncidence 15840 11 5 144 s → s = 66 ∨ s = 176 ∨ s = 396 := by decide +kernel
  exact ⟨hp,ht _ hd hc hlink,hn⟩

private theorem no_twelve (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G)
    (f : G →* Perm (Fin 12)) (hf : Function.Injective f) : False := by
  classical
  let P : Sylow 11 G := default
  let X := Fin 12
  let H := normalizer (P : Set G)
  let C := P.toSubgroup.map f
  let N := normalizer (C : Set (Perm X))
  have hC : Nat.card C = 11 := (card_map_of_injective hf).trans (eleven hG hns P).1
  let Q : Sylow 11 (Perm X) := Sylow.ofCard C (by rw [Nat.card_perm,Nat.card_fin,hC]; decide +kernel)
  have hQ : Q.toSubgroup ≤ alternatingGroup X := by
    rintro _ ⟨x,_,rfl⟩
    exact Perm.mem_alternatingGroup.mpr (sign_eq_one_of_simple_of_two_lt_card (hG ▸ (by decide)) f x)
  have htwo := even_normalizer_card_mul_two_dvd_of_sylow Q hQ
  let s := Perm.sign.comp N.subtype
  change Nat.card s.ker * 2 = Nat.card N at htwo
  let S := H.map f
  have hsub : S ≤ N := le_normalizer_map f (H := P.toSubgroup)
  have hle : S.subgroupOf N ≤ s.ker := by
    intro y hy
    obtain ⟨x,_,he⟩ := (show (y : Perm X) ∈ S from hy)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (y : Perm X) = 1
    rw [← he]
    exact sign_eq_one_of_simple_of_two_lt_card (hG ▸ (by decide)) f x
  have hd := card_dvd_of_le hle
  rw [Nat.card_congr (subgroupOfEquivOfLe hsub).toEquiv,
    show Nat.card S = Nat.card H from card_map_of_injective hf] at hd
  have h := Nat.mul_dvd_mul hd (dvd_refl 2)
  rw [htwo] at h
  have hbad : Nat.card H * 2 ∣ 110 := h.trans (card_normalizer_prime_perm_succ_dvd
    (by decide : Nat.Prime 11) (by decide : Fintype.card X = 11 + 1) C hC)
  rw [show Nat.card H = 110 from (eleven hG hns P).2.2] at hbad
  exact (by decide : ¬ 110 * 2 ∣ 110) hbad

theorem maximal_eleven (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    IsCoatom (normalizer (P : Set G)) := by
  let N := normalizer (P : Set G)
  have hn : Nat.card N = 110 := (eleven hG hns P).2.2
  change IsCoatom N
  refine ⟨?_,?_⟩
  · intro h
    rw [h,card_top,hG] at hn
    omega
  intro H hlt
  by_contra hproper
  have hPH := P.le_normalizer.trans hlt.le
  let R := P.subtype hPH
  have hN : Nat.card (normalizer (R : Set H)) = 110 := by
    rw [show normalizer (R : Set H) = N.subgroupOf H from (subgroupOf_normalizer_eq hPH).symm]
    exact (Nat.card_congr (subgroupOfEquivOfLe hlt.le).toEquiv).trans hn
  have hprod := (normalizer (R : Set H)).card_mul_index
  rw [hN, ← R.card_eq_index_normalizer] at hprod
  have hMprod := H.card_mul_index
  rw [hG,← hprod,mul_assoc] at hMprod
  have hgt := card_lt_of_lt hlt
  rw [hn,← hprod] at hgt
  have hidx := one_lt_index_of_ne_top hproper
  have h144 : Nat.card (Sylow 11 H) * H.index = 144 := by omega
  have ht : ∀ d ∈ (144 : ℕ).divisors, d ≡ 1 [MOD 11] → d = 1 ∨ d = 12 ∨ d = 144 := by decide
  rcases ht _ (Nat.mem_divisors.mpr ⟨⟨_,h144.symm⟩,by decide⟩) (card_sylow_modEq_one 11 H) with h | h | h
  · rw [h] at hgt
    omega
  · have hi : H.index ≤ 12 := by rw [h] at h144; omega
    obtain ⟨f,hf⟩ := exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index H hproper rfl)
    exact no_twelve hG hns f hf
  · rw [h] at h144
    omega

end Erdos1160.Order15840
