module

public import Erdos1160.FiveSquareSharedIndex
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SeedFourteenSmallSylowActionCaps

@[expose] public section

open Finset Subgroup Equiv Erdos1160.SeedThirteen

namespace Erdos1160.Order12600

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem small_action_or_sylow_counts (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 12600) :
    (∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ∈ ([12,14,21,24,28,42] : List ℕ).toFinset) ∨
    (Nat.card (Sylow 5 G) = 126 ∧ (Nat.card (Sylow 7 G) = 50 ∨ Nat.card (Sylow 7 G) = 225) ∧
      ∀ {P Q : Sylow 5 G} {x : G}, x ≠ 1 → x ∈ P → x ∈ Q → P = Q) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let m : ℕ := 504
  have hn : 12600 = 25 * m := rfl
  have hm : ¬ 5 ∣ m := by decide
  have hP (P : Sylow 5 G) : Nat.card P = 25 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (hG.trans hn) hm
  have hns := SeedFourteen.nonsolvable_of_simple_composite_even G (by rw [hG]; decide) (by rw [hG]; decide)
  apply or_iff_not_imp_left.mpr
  intro hno
  have ht : ∀ i ∈ socleFactoredDivisors m, 1 < i → 275 * i ≤ 12600 → (i ≤ 32 → 12600 ∣ i.factorial) →
      (∃ b ∈ socleFactoredDivisors (m / i), 1 < b ∧ b ≡ 1 [MOD 5]) →
      i ∈ ([12,14,21,24,28,42] : List ℕ).toFinset := by decide +kernel
  have hti {P Q : Sylow 5 G} {x : G} (hx : x ≠ 1) (hPx : x ∈ P) (hQx : x ∈ Q) : P = Q := by
    by_contra hne
    let L := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (L : Set G)
    have hle (T : Sylow 5 G) (hle : L ≤ T) : T.toSubgroup ≤ H := by
      let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP T).1
      exact (le_centralizer_iff.mp (hle.trans (Subgroup.le_centralizer (H := T.toSubgroup)))).trans
        (centralizer_le_normalizer _)
    have hPH := hle P inf_le_left
    have hQH := hle Q inf_le_right
    have hH : H ≠ ⊤ := by
      intro he
      let : L.Normal := normalizer_eq_top_iff.mp he
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with hb | htop
      · have hxL : x ∈ L := ⟨hPx, hQx⟩
        exact hx (Subgroup.mem_bot.mp (hb ▸ hxL))
      · have hsmall : Nat.card L ≤ Nat.card P := card_le_of_le inf_le_left
        rw [htop, card_top, hG, hn, (hP P).1] at hsmall
        omega
    have hlarge : 275 ≤ Nat.card H := by
      by_contra! h
      exact hne (sylow_five_eq_in_small_subgroup h (hP P).1 hPH hQH)
    let U := P.subtype hPH
    let V := Q.subtype hQH
    let : Nontrivial (Sylow 5 H) := ⟨⟨U, V, fun h => hne (Sylow.subtype_injective h)⟩⟩
    have hU : Nat.card U = 25 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
    have hu := U.card_mul_index
    rw [hU] at hu
    have hmul := H.card_mul_index
    rw [← hu, hG, hn, Nat.mul_assoc] at hmul
    have hp := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 25) hmul
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
    have hfac := card_core_quotient_dvd_factorial H
    rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hG] at hfac
    have hd := ht H.index (socleFactoredDivisors_eq m ▸ Nat.mem_divisors.mpr ⟨hp ▸ dvd_mul_left _ _, by omega⟩)
      (one_lt_index_of_ne_top hH) ((Nat.mul_le_mul_right H.index hlarge).trans_eq (H.card_mul_index.trans hG))
      (fun _ => hfac) (by
        refine ⟨Nat.card (Sylow 5 H), ?_, Finite.one_lt_card, card_sylow_modEq_one 5 H⟩
        rw [socleFactoredDivisors_eq, ← hp, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
        exact Nat.mem_divisors.mpr ⟨U.card_dvd_index, U.toSubgroup.index_ne_zero_of_finite⟩)
    exact hno ⟨H,hH,hd⟩
  let P₀ : Sylow 5 G := default
  have hr := card_sylow_modEq_one_of_trivial_intersections P₀ (fun hx hu hv => hti hx hu hv)
  rw [(hP P₀).1] at hr
  have hs := cross_sylow_count P₀ (by rw [hG]; decide) hns (hP P₀).2
  have htest : ∀ r ∈ socleFactoredDivisors m, 1 < r → r ≡ 1 [MOD 25] → r = 126 := by decide +kernel
  have h126 := htest _ (socleFactoredDivisors_eq m ▸ hs.1) hs.2.1 hr
  refine ⟨h126,?_,fun hx hu hv => hti hx hu hv⟩
  let Q : Sylow 7 G := default
  have h7 := actual_incidence_conditions 6 (by decide : 2 < 12600) hG
    (by decide : 12600 = 7 * 1800) (by decide) hns Q
  let N := normalizer (Q : Set G)
  have h5free : ¬ 5 ∣ Nat.card N := by
    intro hd
    obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 hd
    let f := Q.toSubgroup.normalizerMonoidHom
    let : IsCyclic Q := isCyclic_of_prime_card h7.1
    have haut : Nat.card (MulAut Q) = 6 := by rw [IsCyclic.card_mulAut,h7.1]; decide
    have hf : f y = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (by decide : Nat.Coprime 5 6) (hy ▸ orderOf_map_dvd f y) (haut ▸ orderOf_dvd_natCard (f y)))
    have hker : y ∈ Q.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hf
    rw [normalizerMonoidHom_ker] at hker
    have hyG : orderOf (y : G) = 5 := (Subgroup.orderOf_coe y).trans hy
    let R := zpowers (y : G)
    have hp : IsPGroup 5 R := IsPGroup.of_card (n := 1) (by rw [pow_one,Nat.card_zpowers,hyG])
    obtain ⟨P,hRP⟩ := hp.exists_le_sylow
    have hyP := hRP (mem_zpowers (y : G))
    have hne : (y : G) ≠ 1 := by intro he; rw [he,orderOf_one] at hyG; contradiction
    have hQN : Q.toSubgroup ≤ normalizer (P : Set G) := by
      intro z hz
      have hc : z * (y : G) * z⁻¹ = y := by
        have he : z * (y : G) = (y : G) * z := mem_centralizer_iff.mp hker z hz
        rw [he,mul_assoc,mul_inv_cancel,mul_one]
      have hy' : (y : G) ∈ (z • P : Sylow 5 G) := by
        change (y : G) ∈ ((z • P : Sylow 5 G) : Set G)
        rw [Sylow.coe_smul]
        exact hc ▸ Set.smul_mem_smul_set hyP
      exact Sylow.smul_eq_iff_mem_normalizer.mp (hti hne hy' hyP)
    have hNP := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer,h126,hG] at hNP
    have hd7 : 7 ∣ Nat.card (normalizer (P : Set G)) := h7.1 ▸ card_dvd_of_le hQN
    omega
  have he : ∀ r ∈ socleFactoredDivisors 1800, primeSylowIncidenceConditions 6 12600 7 r →
      ¬ 5 ∣ 12600 / r → r = 50 ∨ r = 225 := by decide +kernel
  exact he _ (socleFactoredDivisors_eq _ ▸ h7.2.2.1) h7.2.2.2 (h7.2.1 ▸ h5free)

end Erdos1160.Order12600

/-- info: 'Erdos1160.Order12600.small_action_or_sylow_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12600.small_action_or_sylow_counts
