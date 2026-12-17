module

public import Erdos1160.Order4032SylowFusion
import Erdos1160.OrderTwoHundredFiftyTwo
import all Erdos1160.OrderFiveHundredFourSimpleIndex
import all Erdos1160.Order1260SimpleDivisors

/-!
# Generation by elements of orders three and seven at order 4032
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem order4032_no_perm_eight {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (hs : Nat.card (Sylow 7 G) = 288)
    (f : G →* Perm (Fin 8)) (hf : Function.Injective f) : False := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 576) hG (by decide)).1
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 7 := (Subgroup.card_map_of_injective hf).trans hP
  let M := Subgroup.normalizer (P : Set G)
  let N := Subgroup.normalizer (C : Set (Perm (Fin 8)))
  let s := Perm.sign.comp N.subtype
  have hle : M.map f ≤ N := Subgroup.le_normalizer_map f
  let v : M →* N := (f.comp M.subtype).codRestrict N fun x =>
    hle ⟨x, x.property, rfl⟩
  let w : M →* s.ker := v.codRestrict s.ker fun x =>
    (MonoidHom.mem_ker).mpr (sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f x)
  have hw : Function.Injective w := by
    intro x y h
    apply Subtype.ext
    apply hf
    exact congrArg (fun x : s.ker => ((x : N) : Perm (Fin 8))) h
  have hd : Nat.card M ∣ 21 :=
    (Subgroup.card_dvd_of_injective w hw).trans
      (card_even_normalizer_order_seven_perm_eight_dvd C hC)
  have h := M.card_mul_index
  rw [← P.card_eq_index_normalizer, hs, hG] at h
  have h14 : Nat.card M = 14 := by omega
  rw [h14] at hd
  exact (by decide : ¬ 14 ∣ 21) hd

private theorem order4032_index_ge_nine {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 4032)
    (hs : Nat.card (Sylow 7 G) = 288) (H : Subgroup G) (hH : H ≠ ⊤) : 9 ≤ H.index := by
  by_contra! hi
  have hcore : H.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right fun h =>
      hH (top_le_iff.mp (h ▸ H.normalCore_le))
  have ha : Function.Injective (MulAction.toPermHom G (G ⧸ H)) :=
    (MonoidHom.ker_eq_bot_iff _).mp (H.normalCore_eq_ker.symm.trans hcore)
  let e : G ⧸ H ≃ Fin H.index := (Finite.equivFin _).trans (finCongr H.index_eq_card.symm)
  let j : Fin H.index ↪ Fin 8 := Fin.castLEEmb (by omega)
  let b := (Perm.viaEmbeddingHom j).comp e.permCongrHom.toMonoidHom
  have hb : Function.Injective b :=
    (Perm.viaEmbeddingHom_injective j).comp e.permCongrHom.injective
  exact order4032_no_perm_eight hG hs (b.comp (MulAction.toPermHom G (G ⧸ H)))
    (hb.comp ha)

/-- Every Sylow seven and every element of order three generate a simple group of order 4032. -/
theorem order4032_three_seven_generate (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (hns : ¬ Group.IsSolvable G) [Fact (Nat.Prime 7)]
    (P : Sylow 7 G) (x : G) (hx : orderOf x = 3) : P.toSubgroup ⊔ zpowers x = ⊤ := by
  let H := P.toSubgroup ⊔ zpowers x
  by_contra hne
  have hs := order4032_simple_sylow_seven G hG hns
  have hi := order4032_index_ge_nine hG hs H hne
  have hc := H.card_mul_index
  rw [hG] at hc
  have h3 : 3 ∣ Nat.card H := hx ▸ H.orderOf_dvd_natCard ((show zpowers x ≤ H from le_sup_right) (mem_zpowers x))
  have hPH : P.toSubgroup ≤ H := le_sup_left
  let R := P.subtype hPH
  let N := normalizer (P : Set G)
  have h7 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 576) hG (by decide)).1
  have hN : Nat.card N = 14 := by
    have hh := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hs, hG] at hh
    omega
  let M := normalizer (R : Set H)
  have hM : M = N.subgroupOf H := (subgroupOf_normalizer_eq hPH).symm
  have hd14 : Nat.card M ∣ 14 := by
    rw [hM]
    let f : N.subgroupOf H →* N := (H.subtype.comp (N.subgroupOf H).subtype).codRestrict N
      (fun z => z.property)
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun n : N => (n : G)) hab
    exact hN ▸ card_dvd_of_injective f hf
  have hR : Nat.card R = 7 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans h7
  have hd7 : 7 ∣ Nat.card M := hR ▸ card_dvd_of_le R.le_normalizer
  have hm := M.card_mul_index
  rw [← R.card_eq_index_normalizer] at hm
  have ht : Nat.card (Sylow 7 H) ∣ 576 := by
    refine R.card_dvd_index.trans ?_
    have he := R.toSubgroup.card_mul_index
    rw [hR] at he
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp
    rw [he]
    exact (show Nat.card H ∣ 4032 from hG ▸ H.card_subgroup_dvd_card)
  have hcases : ∀ d ∈ (576 : ℕ).divisors, d ≡ 1 [MOD 7] → ∀ m ∈ (14 : ℕ).divisors,
      7 ∣ m → 3 ∣ m * d → m * d ≤ 448 → d = 36 ∧ m * d = 252 := by decide +kernel
  have hsmall : Nat.card H ≤ 448 := by nlinarith [Nat.mul_le_mul_left (Nat.card H) hi]
  obtain ⟨hs36, h252⟩ := hcases _ (Nat.mem_divisors.mpr ⟨ht, by decide⟩) (card_sylow_modEq_one 7 H)
    _ (Nat.mem_divisors.mpr ⟨hd14, by decide⟩) hd7 (hm ▸ h3) (hm ▸ hsmall)
  obtain ⟨D, hDn, hD⟩ := exists_normal_seven_of_card_two_hundred_fifty_two (hm ▸ h252)
  let Q : Sylow 7 H := Sylow.ofCard D (by rw [← hm, h252, hD]; decide +kernel)
  let _ := Sylow.unique_of_normal Q hDn
  have he := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 7 H))
  omega

end Erdos1160
