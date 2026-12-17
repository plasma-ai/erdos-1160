module

public import Erdos1160.Order2520MoverGeneration
public import Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SylowSevenEvenAction
import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order4032SylowFusion
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.RepeatedPrimeCycleNormalizer
import all Erdos1160.Order3960RadicalQuotients

/-! # Maximality of the seven-normalizer at simple order 10080 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order10080

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem seven_sylows (hg : Nat.card G = 10080) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 7 G) = 120 := by
  classical
  let : Fintype (Sylow 7 G) := Fintype.ofFinite _
  have h (P : Sylow 7 G) := actual_incidence_conditions (a := 1440) 5 (by decide : 2 < 10080)
    hg (by decide) (by decide) hns P
  have hc : ∀ r ∈ (1440 : ℕ).divisors, primeSylowIncidenceConditions 5 10080 7 r →
      r = 36 ∨ r = 120 := by decide +kernel
  rcases hc _ (h default).2.2.1 (h default).2.2.2 with hh | hh
  · exfalso
    apply no_faithful_sylow_seven_action_degree_thirty_six_of_even_centralizers
      (fun Q => (h Q).1) hh (injective_sylow_action_of_simple (by rw [hh]; decide)) (⊤ : Subgroup G)
    · intro Q
      have hN : Nat.card (normalizer (Q : Set G)) = 280 := (h Q).2.1.trans (by rw [hh])
      have he := order4032_centralizer_card hns Q (h Q).1 (n := 280) (c := 140)
        hN (by decide +kernel) (by decide)
      simp only [inf_top_eq,he]
      decide
    · intro t
      exact sign_eq_one_of_simple_of_two_lt_card (by omega) _ (t : G)
  · exact hh

private theorem index_fifteen_obstruction (hg : Nat.card G = 10080) (H : Subgroup G)
    (hi : H.index = 15) (P : Sylow 7 G) (hPH : normalizer (P : Set G) ≤ H)
    (hN : Nat.card (normalizer (P : Set G)) = 84) : False := by
  classical
  let X := G ⧸ H
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    rw [← H.normalCore_eq_ker]
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    intro he
    have htop := top_le_iff.mp (he ▸ H.normalCore_le)
    simp [htop] at hi
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1440) hg (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  have hz' := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', hP])
  let s := f z
  have hs : orderOf s = 7 := (orderOf_injective f hf _).trans hz'
  have hfix : Function.fixedPoints s = {((1 : G) : G ⧸ H)} := by
    ext x
    exact Order2520.coset_fixed_by_normalized_sylow P H hPH z hzp x
  let M := normalizer (P : Set G)
  let C := zpowers s
  let N := normalizer (C : Set (Perm X))
  have hmap : P.toSubgroup.map f = C :=
    (congrArg (Subgroup.map f) hzp.symm).trans (MonoidHom.map_zpowers f _)
  have hsub : M.map f ≤ N := by
    change M.map f ≤ normalizer (C : Set (Perm X))
    rw [← hmap]
    exact Subgroup.le_normalizer_map f
  let u := Perm.sign.comp N.subtype
  let v : M →* N := (f.comp M.subtype).codRestrict N fun x => hsub ⟨x, x.property, rfl⟩
  let w : M →* u.ker := v.codRestrict u.ker fun x =>
    (MonoidHom.mem_ker).mpr (sign_eq_one_of_simple_of_two_lt_card (by omega) f x)
  have hw : Function.Injective w := fun x y he => Subtype.ext (hf
    (congrArg (fun t : u.ker => ((t : N) : Perm X)) he))
  have hd := (Nat.mul_dvd_mul (Subgroup.card_dvd_of_injective w hw) (dvd_refl 2)).trans
    (repeated_prime_cycles_normalizer s hs (k := 2) (by decide)
      (by rw [← Nat.card_eq_fintype_card, ← H.index_eq_card, hi]) (by rw [hfix]; simp))
  rw [hN] at hd
  exact (by decide : ¬84 * 2 ∣ 7^2 * (2 : ℕ).factorial * (7-1)) hd

theorem maximal_normalizer (hg : Nat.card G = 10080) (hs : Nat.card (Sylow 7 G) = 120)
    (P : Sylow 7 G) : IsCoatom (normalizer (P : Set G)) := by
  let N := normalizer (P : Set G)
  have hh := N.card_mul_index
  rw [← P.card_eq_index_normalizer, hs, hg] at hh
  have hN : Nat.card N = 84 := by omega
  change IsCoatom N
  refine ⟨fun h => (by rw [h, card_top, hg] at hN; contradiction), ?_⟩
  intro M hlt
  by_contra hproper
  have hNM : N ≤ M := hlt.le
  have hPM := P.le_normalizer.trans hNM
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = 84 := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNM).toEquiv, hN]
  have hprod := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hMprod := M.card_mul_index
  rw [hg, ← hprod, Nat.mul_assoc] at hMprod
  have hdi : Nat.card (Sylow 7 M) * M.index = 120 := by omega
  have hgt := card_lt_of_lt hlt
  rw [hN, ← hprod] at hgt
  have hi := one_lt_index_of_ne_top hproper
  have hc : ∀ r ∈ (120 : ℕ).divisors, r ≡ 1 [MOD 7] → r = 1 ∨ r = 8 ∨ r = 15 ∨ r = 120 := by decide +kernel
  rcases hc _ (Nat.mem_divisors.mpr ⟨⟨_,hdi.symm⟩,by decide⟩) (card_sylow_modEq_one 7 M)
    with h | h | h | h
  · omega
  · rw [h] at hdi
    exact index_fifteen_obstruction hg M (by omega) P hNM hN
  · rw [h] at hdi
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index M hproper (show M.index = 8 by omega)
    let W := P.toSubgroup.map f
    have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1440) hg (by decide)).1
    have hW : Nat.card W = 7 := (card_map_of_injective hf).trans hP
    have hle := card_le_of_le (le_normalizer_map f (H := P.toSubgroup))
    rw [card_map_of_injective hf] at hle
    change Nat.card N ≤ Nat.card (normalizer (W : Set (Perm (Fin 8)))) at hle
    rw [hN] at hle
    exact (by decide : ¬84 ≤ 42) (hle.trans (card_normalizer_order_seven_perm_eight_le _ hW))
  · rw [h] at hdi
    omega

end Erdos1160.Order10080

/-- info: 'Erdos1160.Order10080.maximal_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order10080.maximal_normalizer

/-- info: 'Erdos1160.Order10080.seven_sylows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order10080.seven_sylows
