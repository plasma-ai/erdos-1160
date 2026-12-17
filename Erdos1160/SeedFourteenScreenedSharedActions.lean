module

public import Erdos1160.EvenPrimeSuccessorSylowNormalizer
public import Erdos1160.ScreenedSharedSylowDegree
import all Erdos1160.PrimeSylowNormalizerIncidence
import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

private theorem two_mul_normalizer_dvd_of_faithful_succ_degree
    {G X : Type} [Group G] [Finite G] [IsSimpleGroup G] [Fintype X] [DecidableEq X]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p) (hc : Nat.card X = p + 1)
    (hG : 2 < Nat.card G) (hfac : (p + 1).factorial.factorization p = 1)
    (f : G →* Perm X) (hf : Function.Injective f) :
    Nat.card (normalizer (P : Set G)) * 2 ∣ p * (p - 1) := by
  classical
  have hp := (Fact.out : p.Prime)
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (hc ▸ (by have := hp.pos; omega))
  let C := P.toSubgroup.map f
  let N := normalizer (C : Set (Perm X))
  let H := normalizer (P : Set G)
  have hC : Nat.card C = p := (card_map_of_injective hf).trans hP
  let Q : Sylow p (Perm X) := Sylow.ofCard C (by
    rw [Nat.card_perm,show Nat.card X = p + 1 from hc,hfac,pow_one,hC])
  have hQ : Q.toSubgroup ≤ alternatingGroup X := by
    rintro _ ⟨x,_,rfl⟩
    exact Perm.mem_alternatingGroup.mpr (sign_eq_one_of_simple_of_two_lt_card hG f x)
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
    exact sign_eq_one_of_simple_of_two_lt_card hG f x
  have hd := card_dvd_of_le hle
  rw [Nat.card_congr (subgroupOfEquivOfLe hsub).toEquiv,
    show Nat.card S = Nat.card H from card_map_of_injective hf] at hd
  have h := Nat.mul_dvd_mul hd (dvd_refl 2)
  rw [htwo] at h
  exact h.trans (card_normalizer_prime_perm_succ_dvd hp (Nat.card_eq_fintype_card.symm.trans hc) C hC)


namespace SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem screened_9720 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 9720) :
    ∃ f : G →* Perm (Fin 0), Function.Injective f :=
  exists_faithful_action_of_screened_shared_sylow (p := 3) (a := 5) (m := 40) (u := 243) (v := 81)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem screened_10208 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 10208) :
    ∃ f : G →* Perm (Fin 29), Function.Injective f :=
  exists_faithful_action_of_screened_shared_sylow (p := 2) (a := 5) (m := 319) (u := 32) (v := 16)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem screened_14080 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 14080) :
    ∃ f : G →* Perm (Fin 11), Function.Injective f :=
  exists_faithful_action_of_screened_shared_sylow (p := 2) (a := 8) (m := 55) (u := 256) (v := 128)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem gWith_order9720_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 9720 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 9720 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    obtain ⟨f,hf⟩ := screened_9720 G hG
    have hd := Nat.card_le_card_of_injective f hf
    rw [Nat.card_perm,Nat.card_fin,hG] at hd
    exact (by decide : ¬9720 ≤ (0 : ℕ).factorial) hd
  simp [gWith,he]

theorem gWith_order14080_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 14080 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 14080 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    obtain ⟨f,hf⟩ := screened_14080 G hG
    let g := f.codRestrict (alternatingGroup (Fin 11)) (fun x => Perm.mem_alternatingGroup.mpr
      (sign_eq_one_of_simple_of_two_lt_card (hG ▸ (by decide : 2 < 14080)) f x))
    have hi : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
    have hd := Subgroup.card_dvd_of_injective g hi
    rw [nat_card_alternatingGroup,Nat.card_fin,hG] at hd
    exact (by decide : ¬14080 ∣ (11 : ℕ).factorial / 2) hd
  simp [gWith,he]

theorem gWith_order10208_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 10208 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 10208 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact (Nat.Prime 29) := ⟨by decide⟩
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 10208))
      rw [hG] at h
      omega
    let P : Sylow 29 G := default
    obtain ⟨hP,hN,hr,hcond⟩ := actual_incidence_conditions 3 (by decide : 2 < 10208) hG
      (by decide : 10208 = 29 * 352) (by decide) hns P
    have hrow : ∀ r ∈ (352 : ℕ).divisors, primeSylowIncidenceConditions 3 10208 29 r →
        10208 / r = 116 := by decide +kernel
    obtain ⟨f,hf⟩ := screened_10208 G hG
    let j := (Perm.viaEmbeddingHom (Function.Embedding.some : Fin 29 ↪ Option (Fin 29))).comp f
    have hj : Function.Injective j := (Perm.viaEmbeddingHom_injective _).comp hf
    have hh := two_mul_normalizer_dvd_of_faithful_succ_degree P hP
      (by rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]) (hG ▸ (by decide : 2 < 10208)) (by decide +kernel) j hj
    rw [hN,hrow _ hr hcond] at hh
    exact (by decide : ¬116 * 2 ∣ 29 * (29 - 1)) hh
  simp [gWith,he]

end SeedFourteen
end Erdos1160
