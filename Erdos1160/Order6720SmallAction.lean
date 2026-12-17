module

public import Erdos1160.PrimePowerOneGeneratorCount
public import Erdos1160.OrderFourHundredFortyEightSylow
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.SeedThirteen

/-- The count on a faithful permutation action of degree at most fifteen. -/
def Order6720SmallAction (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ (∀ Q : Sylow 7 G, Nat.card (normalizer (Q : Set G)) = 56) ∧
    ∃ f : G →* Perm (Fin 15), Function.Injective f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order6720_adjoin_seven (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 6720) (hN : ∀ Q : Sylow 7 G, Nat.card (normalizer (Q : Set G)) = 56)
    (P : Sylow 2 G) : Nat.card P = 64 ∧ ∃ x : G, orderOf x = 7 ∧ P.toSubgroup ⊔ zpowers x = ⊤ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hP : Nat.card P = 64 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 6) (k := 105) hG (by decide)).1
  let N := normalizer (P : Set G)
  have hproper : N ≠ ⊤ := by
    intro he
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with he | he
    · have h := hP
      rw [show Nat.card P = Nat.card P.toSubgroup from rfl, he, card_bot] at h
      contradiction
    · have h := hP
      rw [show Nat.card P = Nat.card P.toSubgroup from rfl, he, card_top, hG] at h
      contradiction
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (hG ▸ (by decide : 7 ∣ 6720))
  obtain ⟨y, hy, hn⟩ := prime_order_outside Nat.prime_seven x hx N hproper
  refine ⟨hP, y, hy, ?_⟩
  let H := P.toSubgroup ⊔ zpowers y
  change H = ⊤
  by_contra he
  have hpH : P.toSubgroup ≤ H := le_sup_left
  have h64 : 64 ∣ Nat.card H := hP ▸ card_dvd_of_le hpH
  have hyH : y ∈ H := (show zpowers y ≤ H from le_sup_right) (mem_zpowers y)
  have h7 : 7 ∣ Nat.card H := hy ▸ H.orderOf_dvd_natCard hyH
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => he (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hfactor := card_core_quotient_dvd_factorial H
  rw [← Subgroup.index_eq_card, hc, index_bot, hG, H.index_eq_card_div, hG] at hfactor
  have hlt := (card_lt_of_lt (lt_top_iff_ne_top.mpr he)).trans_eq (card_top.trans hG)
  have htest : ∀ d ∈ socleFactoredDivisors 6720, d < 6720 → 64 ∣ d → 7 ∣ d →
      6720 ∣ (6720 / d).factorial → d = 448 := by decide +kernel
  have hH := htest _ (socleFactoredDivisors_eq 6720 ▸ Nat.mem_divisors.mpr
    ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩) hlt h64 h7 hfactor
  rcases order_four_hundred_forty_eight_has_normal_sylow hH with ⟨R, hRN, hR⟩ | ⟨Q, hQ⟩
  · let S := R.map H.subtype
    have hS : Nat.card S = 7 := (card_map_of_injective H.subtype_injective).trans hR
    let T : Sylow 7 G := Sylow.ofCard S (by rw [hS, hG]; decide +kernel)
    have hSH : S ≤ H := by
      rw [show H = H.subtype.range from H.range_subtype.symm]
      exact map_le_range _ _
    have hSN : (S.subgroupOf H).Normal := by
      change ((R.map H.subtype).comap H.subtype).Normal
      rwa [comap_map_eq_self_of_injective H.subtype_injective]
    have hHN : H ≤ normalizer (T : Set G) := (normal_subgroupOf_iff_le_normalizer hSH).mp hSN
    have hle := card_le_of_le hHN
    rw [hH, hN T] at hle
    omega
  · let P' := P.subtype hpH
    let : (Q : Subgroup H).Normal := hQ
    obtain ⟨z, hz⟩ := MulAction.exists_smul_eq H Q P'
    have hEq : P' = Q := hz.symm.trans Sylow.smul_eq_of_normal
    have hnP : (P.toSubgroup.subgroupOf H).Normal := by
      change (P' : Subgroup H).Normal
      rwa [hEq]
    exact hn ((normal_subgroupOf_iff_le_normalizer hpH).mp hnP hyH)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order6720_small_action_le : gWith Order6720SmallAction 6720 ≤ 46009701534740225458176000 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAmbient : Nat.card (Perm (Fin 15)) = 2 ^ 11 * 638512875 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  have hcard (S : Sylow 2 (Perm (Fin 15))) : Nat.card S = 2 ^ 11 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S hAmbient (by decide +kernel)).1
  have h6 (T : Type) [Group T] [Finite T] (hT : Nat.card T = 2 ^ 6) :
      Nat.card {U : Subgroup T // Nat.card U = 2 ^ 6} ≤ 1 := card_subgroups_full_order_le_one T hT
  have h7 := card_subgroups_prime_power_step_le (a := 6) Nat.prime_two (by decide : 6 ≤ 6) (by decide +kernel) h6
  have h8 := card_subgroups_prime_power_step_le (a := 7) Nat.prime_two (by decide : 6 ≤ 7) (by decide +kernel) h7
  have h9 := card_subgroups_prime_power_step_le (a := 8) Nat.prime_two (by decide : 6 ≤ 8) (by decide +kernel) h8
  have h10 := card_subgroups_prime_power_step_le (a := 9) Nat.prime_two (by decide : 6 ≤ 9) (by decide +kernel) h9
  have h11 := card_subgroups_prime_power_step_le (a := 10) Nat.prime_two (by decide : 6 ≤ 10) (by decide +kernel) h10
  have hx : Nat.card {z : Perm (Fin 15) // orderOf z = 7} ≤ Nat.factorial 15 := by
    calc
      _ ≤ Nat.card (Perm (Fin 15)) := Nat.card_le_card_of_injective
        (fun z : {z : Perm (Fin 15) // orderOf z = 7} => z.val) Subtype.val_injective
      _ = _ := by rw [Nat.card_perm, Nat.card_fin]
  apply (gWith_le_prime_power_marks_one_generator_of_exists (A := Perm (Fin 15)) (p := 2) (q := 7) (u := 64)
    (B := 2 ^ 45) Order6720SmallAction Nat.prime_two (fun S => (h11 _ (hcard S)).trans (by decide))
    ?_ (fun _ _ h => h.2.2)).trans
  · exact (Nat.mul_le_mul_left _ hx).trans_eq (by decide)
  · intro G hG hF P
    let : IsSimpleGroup G := hF.1
    exact order6720_adjoin_seven G hG hF.2.1 P

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.gWith_order6720_small_action_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.gWith_order6720_small_action_le
