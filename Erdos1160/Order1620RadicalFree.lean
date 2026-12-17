module

public import Erdos1160.FourSylowThree
public import Erdos1160.PrimitiveFullSylowThree

import Erdos1160.External.Burnside.Burnside
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Transfer

/-!
# The solvable radical at order 1620
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

variable {G : Type} [Group G] [Finite G]

local instance order1620PrimeTwoFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order1620PrimeThreeFact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order1620PrimeFiveFact : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem solvable_of_card_dvd_prime_powers (p q a b : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hG : Nat.card G ∣ p ^ a * q ^ b) : Group.IsSolvable G := by
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul hG
  obtain ⟨u, _, rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hc
  obtain ⟨v, _, rfl⟩ := (Nat.dvd_prime_pow hq.out).mp hd
  exact burnside_solvable he

private theorem solvable_of_card_dvd_810 (hG : Nat.card G ∣ 810) : Group.IsSolvable G := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 2 * 405 from hG)
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with ha | ha
  · exact solvable_of_card_dvd_prime_powers 3 5 4 1
      (by rwa [hab, ha, one_mul])
  have hG' : Nat.card G = 2 * b := by rw [hab, ha]
  have hbodd : ¬ 2 ∣ b := fun hd => (by decide : ¬ 2 ∣ 405) (hd.trans hb)
  let P : Sylow 2 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := b)
    (by simpa only [pow_one] using hG') hbodd
  have hcyc : IsCyclic P := isCyclic_of_prime_card (by simpa only [pow_one] using hP.1)
  have hmin : (Nat.card G).minFac = 2 :=
    (Nat.minFac_eq_two_iff _).mpr (hG'.symm ▸ dvd_mul_right _ _)
  let K := (MonoidHom.transferSylow P (hcyc.normalizer_le_centralizer hmin)).ker
  have hcomp : K.IsComplement' (P : Subgroup G) := hcyc.isComplement' hmin
  have hK : Nat.card K = b := hcomp.index_eq_card.symm.trans hP.2
  let : Group.IsSolvable K := solvable_of_card_dvd_prime_powers 3 5 4 1 (hK.symm ▸ hb)
  have hQ : Nat.card (G ⧸ K) = 2 := by
    rw [← K.index_eq_card, hcomp.symm.index_eq_card]
    simpa only [pow_one] using hP.1
  let : Group.IsSolvable (G ⧸ K) := solvable_of_card_dvd_prime_powers 2 2 1 0 (by rw [hQ]; decide)
  exact Group.isSolvable_of_subgroup_quotient K

private theorem order1620_no_index_two_or_five (hG : Nat.card G = 1620)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (H : Subgroup G) : ¬ (H.index = 2 ∨ H.index = 5) := by
  intro hi
  rcases hi with h2 | h5
  · have hc := H.card_mul_index
    rw [h2, hG] at hc
    have hH : Nat.card H = 810 := by omega
    have hb := hrad H (H.normal_of_index_eq_two h2) (solvable_of_card_dvd_810 (by rw [hH]))
    rw [hb, Subgroup.card_bot] at hH
    omega
  · let K := H.normalCore
    have hm : 5 ∣ K.index := h5 ▸ Subgroup.index_dvd_of_le H.normalCore_le
    have hK' : Nat.card K ∣ 324 := by
      obtain ⟨j, hj⟩ := hm
      have h := K.card_mul_index
      rw [hj, hG] at h
      refine ⟨j, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) ?_⟩
      calc
        5 * 324 = 1620 := rfl
        _ = Nat.card K * (5 * j) := h.symm
        _ = _ := by ac_rfl
    have hb := hrad K inferInstance (solvable_of_card_dvd_prime_powers 2 3 2 4 hK')
    have hd := card_core_quotient_dvd_factorial H
    change Nat.card (G ⧸ K) ∣ H.index.factorial at hd
    rw [← K.index_eq_card, hb, Subgroup.index_bot, hG, h5] at hd
    exact (by decide : ¬ 1620 ∣ Nat.factorial 5) hd

private theorem order1620_sylow_three_stabilizer_isCoatom [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 1620)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (hcount : Nat.card (Sylow 3 G) = 10) (P : Sylow 3 G) :
    IsCoatom (stabilizer G P) := by
  rw [P.stabilizer_eq_normalizer]
  let H := normalizer (P : Set G)
  have hi : H.index = 10 := P.card_eq_index_normalizer.symm.trans hcount
  have hH : H ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hi; omega
  refine ⟨hH, fun K hHK => ?_⟩
  have hd : K.index ∣ 10 := hi ▸ Subgroup.index_dvd_of_le hHK.le
  have htest : ∀ d : Fin 11, (d : ℕ) ∣ 10 →
      (d : ℕ) = 1 ∨ (d : ℕ) = 2 ∨ (d : ℕ) = 5 ∨ (d : ℕ) = 10 := by decide +kernel
  have hc : K.index = 1 ∨ K.index = 2 ∨ K.index = 5 ∨ K.index = 10 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
  rcases hc with he | he | he | he
  · exact Subgroup.index_eq_one.mp he
  · exact (order1620_no_index_two_or_five hG hrad K (Or.inl he)).elim
  · exact (order1620_no_index_two_or_five hG hrad K (Or.inr he)).elim
  · have h₁ := H.card_mul_index
    have h₂ := K.card_mul_index
    rw [hi] at h₁
    rw [he] at h₂
    have hlt : Nat.card H < Nat.card K := Subgroup.card_lt_of_lt hHK
    omega

/-- A group of order 1620 has a nontrivial solvable normal subgroup. -/
theorem not_order1620_radical_free (hG : Nat.card G = 1620)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : False := by
  classical
  let P : Sylow 3 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 20) hG (by decide)
  have hd : Nat.card (Sylow 3 G) ∣ 20 := P.card_dvd_index.trans (dvd_of_eq hP.2)
  have htest : ∀ d : Fin 21, (d : ℕ) ∣ 20 → (d : ℕ) ≡ 1 [MOD 3] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 4 ∨ (d : ℕ) = 10 := by decide +kernel
  have hc := htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 3 G)
  have hc₁ : Nat.card (Sylow 3 G) ≠ 1 := by
    intro h
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hb := hrad P P.normal_of_subsingleton inferInstance
    have hcard : Nat.card (P : Subgroup G) = 3 ^ 4 := hP.1
    rw [hb, Subgroup.card_bot] at hcard
    omega
  let X := Sylow 3 G
  let H := normalizer (P : Set G)
  let f := MulAction.toPermHom G X
  have hker : f.ker ≤ H := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm X => v P) (MonoidHom.mem_ker.mp hx)
  have hinj (hi : Nat.card X = 4 ∨ Nat.card X = 10) : Function.Injective f := by
    have hsmall : Group.IsSolvable f.ker := by
      have h := H.card_mul_index
      have hindex : H.index = Nat.card X := P.card_eq_index_normalizer.symm
      rw [hindex, hG] at h
      rcases hi with he | he
      · rw [he] at h
        have hH : Nat.card H = 405 := by omega
        exact solvable_of_card_dvd_prime_powers 3 5 4 1
          (by
            change Nat.card f.ker ∣ 405
            exact hH ▸ Subgroup.card_dvd_of_le hker)
      · rw [he] at h
        have hH : Nat.card H = 162 := by omega
        exact solvable_of_card_dvd_prime_powers 2 3 1 4
          (by
            change Nat.card f.ker ∣ 162
            exact hH ▸ Subgroup.card_dvd_of_le hker)
    exact (MonoidHom.ker_eq_bot_iff f).mp (hrad f.ker inferInstance hsmall)
  have hc₄ : Nat.card X ≠ 4 := by
    intro h
    have hle := Nat.card_le_card_of_injective f (hinj (Or.inl h))
    rw [Nat.card_perm, hG, h] at hle
    exact (by decide : ¬ 1620 ≤ Nat.factorial 4) hle
  have hc₁₀ : Nat.card X = 10 := ((hc.resolve_left hc₁).resolve_left hc₄)
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by rw [hc₁₀]; decide)
  let : Fintype X := Fintype.ofFinite X
  have hF : Fintype.card X = 10 := Nat.card_eq_fintype_card.symm.trans hc₁₀
  let : IsPreprimitive G X := (isCoatom_stabilizer_iff_preprimitive G P).mp
    (order1620_sylow_three_stabilizer_isCoatom hG hrad hc₁₀ P)
  let map : X →ₑ[f.rangeRestrict] X := ⟨id, fun _ _ => rfl⟩
  have hprim : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := map) Function.surjective_id
  let R := (P : Subgroup G).map f
  have hR : Nat.card R = 3 ^ 4 := (Subgroup.card_map_of_injective (hinj (Or.inr hc₁₀))).trans hP.1
  have hfull : Nat.card R = 3 ^ (Nat.card (Perm X)).factorization 3 := by
    rw [hR, Nat.card_perm, hc₁₀]
    decide +kernel
  have hA := alternatingGroup_le_of_isPreprimitive_of_sylow_three_le (by omega : 3 ≤ Fintype.card X)
    f.range hprim (Sylow.ofCard R hfull) (Subgroup.map_le_range _ _)
  have hAut : Nat.card (alternatingGroup X) = 1814400 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, hF]
    decide
  have hr := Subgroup.card_ker_mul_card_range f
  rw [(MonoidHom.ker_eq_bot_iff f).mpr (hinj (Or.inr hc₁₀)), Subgroup.card_bot, one_mul, hG] at hr
  have hle := Subgroup.card_le_of_le hA
  rw [hAut, hr] at hle
  omega

/-- A nontrivial radical-free group whose order divides 1620 has order
60, 180, or 540. -/
theorem card_eq_60_or_180_or_540_of_radical_free_dvd_1620 (hd : Nat.card G ∣ 1620)
    (hG : 1 < Nat.card G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card G = 60 ∨ Nat.card G = 180 ∨ Nat.card G = 540 := by
  have hnon : ¬ Group.IsSolvable G := fun h => by
    let : Group.IsSolvable G := h
    have hb := hrad ⊤ inferInstance inferInstance
    have hcard := (Subgroup.card_top (G := G)).symm.trans
      (show Nat.card (⊤ : Subgroup G) = 1 from hb.symm ▸ Subgroup.card_bot)
    omega
  have h810 : ¬ Nat.card G ∣ 810 := fun h => hnon (solvable_of_card_dvd_810 h)
  have h324 : ¬ Nat.card G ∣ 324 := fun h =>
    hnon (solvable_of_card_dvd_prime_powers 2 3 2 4 h)
  have h20 : ¬ Nat.card G ∣ 20 := fun h =>
    hnon (solvable_of_card_dvd_prime_powers 2 5 2 1 h)
  have h1620 : Nat.card G ≠ 1620 := fun h => not_order1620_radical_free h hrad
  have htest : ∀ d : Fin 1621, (d : ℕ) ∣ 1620 → ¬ (d : ℕ) ∣ 810 → ¬ (d : ℕ) ∣ 324 →
      ¬ (d : ℕ) ∣ 20 → (d : ℕ) ≠ 1620 → (d : ℕ) = 60 ∨ (d : ℕ) = 180 ∨ (d : ℕ) = 540 := by
    decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd h810 h324 h20 h1620

end Erdos1160

/-- info: 'Erdos1160.card_eq_60_or_180_or_540_of_radical_free_dvd_1620' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_eq_60_or_180_or_540_of_radical_free_dvd_1620
