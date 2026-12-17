module

public import Erdos1160.PrimeSylowNormalizerIncidence
public import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.SevenReflectionObstruction
import all Erdos1160.OrderFiveHundredFourSimpleIndex

/-! # Sylow seven normalizers at simple order 5040 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5040

local instance order5040SevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven_sylow_cases {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5040) (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G) :
    Nat.card P = 7 ∧ (Nat.card (Sylow 7 G) = 36 ∧ Nat.card (normalizer (P : Set G)) = 140 ∨
      Nat.card (Sylow 7 G) = 120 ∧ Nat.card (normalizer (P : Set G)) = 42) := by
  obtain ⟨hp, hn, hd, ht⟩ := actual_incidence_conditions (a := 720) 5
    (by decide : 2 < 5040) hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (720 : ℕ).divisors, primeSylowIncidenceConditions 5 5040 7 r →
      r = 36 ∨ r = 120 := by decide +kernel
  refine ⟨hp, ?_⟩
  rcases test _ hd ht with h | h
  · exact Or.inl ⟨h, by simpa only [h] using hn⟩
  · exact Or.inr ⟨h, by simpa only [h] using hn⟩

theorem seven_centralizer_cases {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G) (hp : Nat.card P = 7)
    (hn : Nat.card (normalizer (P : Set G)) = 42) :
    Nat.card (centralizer (P : Set G)) = 7 ∨ Nat.card (centralizer (P : Set G)) = 14 ∨
      Nat.card (centralizer (P : Set G)) = 21 := by
  obtain ⟨hh, hd, ht⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hp
  rw [hn] at hh
  have test : ∀ d ∈ (6 : ℕ).divisors, 1 < d → d = 2 ∨ d = 3 ∨ d = 6 := by decide
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) ht with h | h | h <;>
    rw [h] at hh <;> omega

private theorem seven_normalizer_no_perm_eight {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5040) (hs : Nat.card (Sylow 7 G) = 120)
    (f : G →* Perm (Fin 8)) (hf : Function.Injective f) : False := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 720) hG (by decide)).1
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
  have h42 : Nat.card M = 42 := by omega
  rw [h42] at hd
  exact (by decide : ¬ 42 ∣ 21) hd

private theorem seven_normalizer_index_ge_nine {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 5040)
    (hs : Nat.card (Sylow 7 G) = 120) (H : Subgroup G) (hH : H ≠ ⊤) : 9 ≤ H.index := by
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
  exact seven_normalizer_no_perm_eight hG hs (b.comp (MulAction.toPermHom G (G ⧸ H)))
    (hb.comp ha)

theorem seven_overgroup_index {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5040) (hs : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G)
    (H : Subgroup G) (hlt : normalizer (P : Set G) < H) (hproper : H ≠ ⊤) : H.index = 15 := by
  let N := normalizer (P : Set G)
  have hn := N.card_mul_index
  rw [← P.card_eq_index_normalizer, hs, hG] at hn
  have hN : Nat.card N = 42 := by omega
  have hNH : N ≤ H := hlt.le
  have hPH := P.le_normalizer.trans hNH
  let R := P.subtype hPH
  have hRN : normalizer (R : Set H) = N.subgroupOf H := (subgroupOf_normalizer_eq hPH).symm
  have hNc : Nat.card (normalizer (R : Set H)) = 42 := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNH).toEquiv, hN]
  have hprod := (normalizer (R : Set H)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hHprod := H.card_mul_index
  rw [hG, ← hprod, Nat.mul_assoc] at hHprod
  have hdi : Nat.card (Sylow 7 H) * H.index = 120 := by omega
  have hgt := card_lt_of_lt hlt
  change Nat.card N < Nat.card H at hgt
  rw [hN, ← hprod] at hgt
  have hi := seven_normalizer_index_ge_nine hG hs H hproper
  have hc : ∀ r ∈ (120 : ℕ).divisors, r ≡ 1 [MOD 7] →
      r = 1 ∨ r = 8 ∨ r = 15 ∨ r = 120 := by decide +kernel
  rcases hc _ (Nat.mem_divisors.mpr ⟨⟨_, hdi.symm⟩, by decide⟩) (card_sylow_modEq_one 7 H)
    with h | h | h | h <;> rw [h] at hdi <;> omega

end Erdos1160.Order5040
