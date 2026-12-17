module

public import Erdos1160.FreeCosetPrimeNormalizer
import Erdos1160.Order2520MoverGeneration
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.RepeatedPrimeCycleNormalizer

/-! # Small coset actions at simple order 13440 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order13440

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

omit [IsSimpleGroup G] in
private theorem five_normalizer_card (hg : Nat.card G = 13440)
    (h₅ : Nat.card (Sylow 5 G) = 336) (P : Sylow 5 G) :
    Nat.card (normalizer (P : Set G)) = 40 := by
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hg, h₅] at h
  omega

theorem index_ne_fifteen (hg : Nat.card G = 13440) (h₅ : Nat.card (Sylow 5 G) = 336)
    (H : Subgroup G) : H.index ≠ 15 := by
  intro hi
  let P : Sylow 5 G := default
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2688) hg (by decide)).1
  have h := H.card_mul_index
  rw [hi, hg] at h
  have hn := two_mul_normalizer_dvd_of_free_cosets P hP (k := 3) (by decide)
    (by omega) H (fun he => by simp [he] at hi) hi (by omega)
  rw [five_normalizer_card hg h₅ P] at hn
  exact (by decide : ¬40 * 2 ∣ 5^3 * (3 : ℕ).factorial * (5-1)) hn

omit [IsSimpleGroup G] in
private theorem exists_five_normalizer_le_of_index_sixteen (hg : Nat.card G = 13440)
    (h₅ : Nat.card (Sylow 5 G) = 336) (H : Subgroup G) (hi : H.index = 16) :
    ∃ P : Sylow 5 G, normalizer (P : Set G) ≤ H := by
  have h := H.card_mul_index
  rw [hi, hg] at h
  have hH : Nat.card H = 840 := by omega
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
  let T := zpowers (y : G)
  have hT : Nat.card T = 5 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe y).trans hy)
  let P := Sylow.ofCard (p := 5) T (by rw [hT,hg]; decide +kernel)
  have hPH : P.toSubgroup ≤ H := zpowers_le.mpr y.property
  let Q := P.subtype hPH
  let N := normalizer (P : Set G)
  let U := normalizer (Q : Set H)
  have hU : U = N.subgroupOf H := (subgroupOf_normalizer_eq hPH).symm
  have hmap : U.map H.subtype ≤ N := by
    rintro _ ⟨t, ht, rfl⟩
    exact (show t ∈ N.subgroupOf H from hU ▸ ht)
  have hcard := card_dvd_of_le hmap
  rw [card_map_of_injective H.subtype_injective, five_normalizer_card hg h₅ P] at hcard
  have hm := U.card_mul_index
  rw [← Q.card_eq_index_normalizer, hH] at hm
  have hcases : ∀ d ∈ (40 : ℕ).divisors, (840 / d) ≡ 1 [MOD 5] → d ∣ 840 → d = 40 := by
    decide +kernel
  have hd : Nat.card U = 40 := hcases _ (Nat.mem_divisors.mpr ⟨hcard, by decide⟩)
    (by rw [← hm, Nat.mul_div_cancel_left _ Nat.card_pos]; exact card_sylow_modEq_one 5 H)
    ⟨_, hm.symm⟩
  have he : U.map H.subtype = N := eq_of_le_of_card_ge hmap (by
    rw [card_map_of_injective H.subtype_injective, hd, five_normalizer_card hg h₅ P])
  refine ⟨P,?_⟩
  change N ≤ H
  rw [← he]
  exact map_subtype_le U

theorem index_ne_sixteen (hg : Nat.card G = 13440) (h₅ : Nat.card (Sylow 5 G) = 336)
    (H : Subgroup G) : H.index ≠ 16 := by
  classical
  intro hi
  obtain ⟨P, hPH⟩ := exists_five_normalizer_le_of_index_sixteen hg h₅ H hi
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
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2688) hg (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP])
  have hz' := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', hP])
  let s := f z
  have hs : orderOf s = 5 := (orderOf_injective f hf _).trans hz'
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
    (repeated_prime_cycles_normalizer s hs (k := 3) (by decide)
      (by rw [← Nat.card_eq_fintype_card, ← H.index_eq_card, hi]) (by rw [hfix]; simp))
  rw [five_normalizer_card hg h₅ P] at hd
  exact (by decide : ¬40 * 2 ∣ 5^3 * (3 : ℕ).factorial * (5-1)) hd

/-- A small coset action rules out the seven-normalizer of order 112. -/
theorem seven_count_ne_one_twenty (hg : Nat.card G = 13440) (h₅ : Nat.card (Sylow 5 G) = 336)
    (hsmall : ∃ H : Subgroup G, H.index = 15 ∨ H.index = 16 ∨ H.index = 21 ∨ H.index = 35) :
    Nat.card (Sylow 7 G) ≠ 120 := by
  intro h₇
  obtain ⟨H, hi | hi | hi⟩ := hsmall
  · exact index_ne_fifteen hg h₅ H hi
  · exact index_ne_sixteen hg h₅ H hi
  let P : Sylow 7 G := default
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1920) hg (by decide)).1
  have hn := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hg, h₇] at hn
  have hN : Nat.card (normalizer (P : Set G)) = 112 := by omega
  have hH := H.card_mul_index
  rcases hi with hi | hi
  · rw [hi, hg] at hH
    have hd := two_mul_normalizer_dvd_of_free_cosets P hP (k := 3) (by decide) (by omega) H
      (fun he => by simp [he] at hi) hi (by omega)
    rw [hN] at hd
    exact (by decide : ¬112 * 2 ∣ 7^3 * (3 : ℕ).factorial * (7-1)) hd
  · rw [hi, hg] at hH
    have hd := two_mul_normalizer_dvd_of_free_cosets P hP (k := 5) (by decide) (by omega) H
      (fun he => by simp [he] at hi) hi (by omega)
    rw [hN] at hd
    exact (by decide : ¬112 * 2 ∣ 7^5 * (5 : ℕ).factorial * (7-1)) hd

end Erdos1160.Order13440

/-- info: 'Erdos1160.Order13440.seven_count_ne_one_twenty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order13440.seven_count_ne_one_twenty
