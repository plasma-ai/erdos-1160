module

public import Erdos1160.OddSylowCentralizingInvolution
public import Erdos1160.SylowFourInvolutionFusion
public import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.OrderFourHundredTwenty
import all Erdos1160.Order1980Simple
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem gWith_order11628_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 11628 = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = 11628 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    let : Fact (Nat.Prime 19) := ⟨by decide⟩
    have htwo : 2 ∣ Nat.card G := hG ▸ (by decide : 2 ∣ 11628)
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp htwo
      rw [hG] at h
      omega
    have hin₁ (P : Sylow 17 G) := actual_incidence_conditions 3 (by decide : 2 < 11628) hG
      (by decide : 11628 = 17 * 684) (by decide) hns P
    have hin₂ (P : Sylow 19 G) := actual_incidence_conditions 3 (by decide : 2 < 11628) hG
      (by decide : 11628 = 19 * 612) (by decide) hns P
    have hrow₁ : ∀ r ∈ (684 : ℕ).divisors, primeSylowIncidenceConditions 3 11628 17 r →
        ¬2 ∣ r := by decide +kernel
    have hrow₂ : ∀ r ∈ (612 : ℕ).divisors, primeSylowIncidenceConditions 3 11628 19 r →
        ¬2 ∣ r := by decide +kernel
    obtain ⟨P,t,ht,htP⟩ := exists_centralizing_involution_of_odd_prime_sylow_count hns htwo
      (fun S => (hin₁ S).1) (hrow₁ _ (hin₁ default).2.2.1 (hin₁ default).2.2.2)
    obtain ⟨Q,u,hu,huQ⟩ := exists_centralizing_involution_of_odd_prime_sylow_count hns htwo
      (fun S => (hin₂ S).1) (hrow₂ _ (hin₂ default).2.2.1 (hin₂ default).2.2.2)
    let T : Sylow 2 G := default
    obtain ⟨hT,hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 2907) hG (by decide)
    have hc := isConj_of_orderOf_eq_two_of_noncentral_sylow_four T hT
      (noncentral_sylow_normalizer_of_simple T (by omega) (by omega)) hu ht
    let C := centralizer ({t} : Set G)
    have h₁ : 17 ∣ Nat.card C := (hin₁ P).1 ▸ card_dvd_centralizer_singleton_of_isConj (IsConj.refl t) P htP
    have h₂ : 19 ∣ Nat.card C := (hin₂ Q).1 ▸ card_dvd_centralizer_singleton_of_isConj hc Q huQ
    have h₃ : 2 ∣ Nat.card C := ht ▸ C.orderOf_dvd_natCard (mem_centralizer_singleton_iff.mpr rfl)
    have hne : C ≠ ⊤ := by
      intro he
      have hZ : zpowers t ≤ center G := zpowers_le.mpr
        ((centralizer_eq_top_iff_subset.mp he) (Set.mem_singleton t))
      let : (zpowers t).Normal := Subgroup.normal_of_le_center hZ
      have hd : Nat.card (zpowers t) = 2 := (Nat.card_zpowers _).trans ht
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (zpowers t) with h | h <;> rw [h] at hd
      · simp at hd
      · rw [card_top,hG] at hd
        omega
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index C hne rfl
    have hfac := Subgroup.card_dvd_of_injective f hf
    rw [Nat.card_perm,Nat.card_fin,C.index_eq_card_div,hG] at hfac
    have hcdiv := hG ▸ C.card_subgroup_dvd_card
    have hbad : ∀ d ∈ (11628 : ℕ).divisors, 17 ∣ d → 19 ∣ d → 2 ∣ d →
        ¬11628 ∣ (11628 / d).factorial := by decide +kernel
    exact hbad _ (Nat.mem_divisors.mpr ⟨hcdiv,by decide⟩) h₁ h₂ h₃ hfac
  simp [gWith,hempty]

end Erdos1160.SeedFourteen
