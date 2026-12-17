module

public import Erdos1160.SharedSylowDegreeBound
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.RepeatedPrimeCycleNormalizer
import all Erdos1160.Order3960RadicalQuotients
import Erdos1160.SeedThirteenPrimeSocleDivisors
import Mathlib.Data.Fintype.Option

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem false_of_simple_order6336 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6336) : False := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hh
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hh)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 6336)
    omega
  let P : Sylow 11 G := default
  let H := normalizer (P : Set G)
  have h11 := actual_incidence_conditions 4 (by decide : 2 < 6336) hG
    (by decide : 6336 = 11 * 576) (by decide) hns P
  have ht : ∀ d ∈ socleFactoredDivisors 576, primeSylowIncidenceConditions 4 6336 11 d → d = 144 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  have hH : Nat.card H = 44 := by
    change Nat.card (normalizer (P : Set G)) = 44
    rw [h11.2.1, ht _ h11.2.2.1 h11.2.2.2]
  obtain ⟨K, hK, hK64, hK33⟩ := exists_subgroup_of_shared_sylow_bound
    (p := 2) (a := 6) (m := 99) (u := 64) (v := 32) (D := 33)
    Nat.prime_two hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  let X := G ⧸ K
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun he => hK (top_le_iff.mp (he ▸ K.normalCore_le)))
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (K.normalCore_eq_ker.symm.trans hcore)
  have hd := card_dvd_of_injective f hf
  rw [Nat.card_perm, hG] at hd
  have hind := K.card_mul_index
  rw [hG] at hind
  have h99 : K.index ∣ 99 := by
    obtain ⟨u, hu⟩ := hK64
    rw [hu, Nat.mul_assoc] at hind
    exact ⟨u, (show u * K.index = 99 by omega).symm.trans (Nat.mul_comm _ _)⟩
  have htest : ∀ d ∈ socleFactoredDivisors 99, d ≤ 33 → 6336 ∣ d.factorial → d = 11 ∨ d = 33 := by decide +kernel
  have hdeg : Nat.card X = 11 ∨ Nat.card X = 33 := htest _ (socleFactoredDivisors_eq 99 ▸
    Nat.mem_divisors.mpr ⟨K.index_eq_card ▸ h99, by decide⟩) (K.index_eq_card ▸ hK33) hd
  let j : X ↪ Option X := Function.Embedding.some
  let F := (Perm.viaEmbeddingHom j).comp f
  have hF : Function.Injective F := (Perm.viaEmbeddingHom_injective j).comp hf
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 11 (by rw [h11.1])
  have hz' : orderOf (z : G) = 11 := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', h11.1])
  let s := F z
  let C := zpowers s
  let N := normalizer (C : Set (Perm (Option X)))
  have hs : orderOf s = 11 := (orderOf_injective F hF (z : G)).trans hz'
  have hC : Nat.card C = 11 := (Nat.card_zpowers s).trans hs
  have hmap : P.toSubgroup.map F = C :=
    (congrArg (Subgroup.map F) hzp.symm).trans (MonoidHom.map_zpowers F _)
  have hsub : H.map F ≤ N := by
    change H.map F ≤ normalizer (C : Set (Perm (Option X)))
    rw [← hmap]
    exact le_normalizer_map F
  have hdiv : 44 ∣ Nat.card N := by
    simpa only [Subgroup.card_map_of_injective hF, hH] using Subgroup.card_dvd_of_le hsub
  rcases hdeg with hd | hd
  · have hc : Fintype.card (Option X) = 11 + 1 := by
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hd]
    exact (by decide : ¬ 44 ∣ 11 * (11 - 1)) (hdiv.trans
      (card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 11) hc C hC))
  · have hc : Fintype.card (Option X) = 3 * 11 + 1 := by
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hd]
    have hfree (Q : X) : f z Q ≠ Q := by
      intro hx
      have hzQ : (z : G) ∈ MulAction.stabilizer G Q := MulAction.mem_stabilizer_iff.mpr hx
      have hidx : (MulAction.stabilizer G Q).index = 33 := by
        rw [MulAction.index_stabilizer, MulAction.orbit_eq_univ, Set.ncard_univ, hd]
      have hcard := (MulAction.stabilizer G Q).card_mul_index
      rw [hidx, hG] at hcard
      have hdvd := (MulAction.stabilizer G Q).orderOf_dvd_natCard hzQ
      exact (by decide : ¬ 11 ∣ 192) (hz' ▸ (show Nat.card (MulAction.stabilizer G Q) = 192 by omega) ▸ hdvd)
    have hfix : Function.fixedPoints s = {none} := by
      ext y
      cases y with
      | none =>
        change s none = none ↔ none = none
        exact iff_of_true ((f z).viaEmbedding_apply_of_notMem j none (by
          rintro ⟨y, he⟩; cases he)) rfl
      | some x =>
        change (f z).viaEmbedding j (j x) = j x ↔ some x = none
        rw [Perm.viaEmbedding_apply, j.injective.eq_iff]
        simp [hfree x]
    let u := Perm.sign.comp N.subtype
    have hEven : (H.map F).subgroupOf N ≤ u.ker := by
      intro y hy
      obtain ⟨x, _, he⟩ := (show (y : Perm (Option X)) ∈ H.map F from hy)
      apply MonoidHom.mem_ker.mpr
      change Perm.sign (y : Perm (Option X)) = 1
      rw [← he]
      exact sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) F x
    have hdvd := Subgroup.card_dvd_of_le hEven
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub).toEquiv,
      Subgroup.card_map_of_injective hF, hH] at hdvd
    have hbad := (Nat.mul_dvd_mul hdvd (dvd_refl 2)).trans
      (repeated_prime_cycles_normalizer s hs (k := 3) (by decide) hc (by rw [hfix]; simp))
    exact (by decide : ¬ 44 * 2 ∣ 11 ^ 3 * Nat.factorial 3 * (11 - 1)) hbad

theorem gWith_order6336_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 6336 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 6336 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hi⟩
    exact @false_of_simple_order6336 G hi hG
  simp [gWith, he]

end Erdos1160.SeedThirteen
