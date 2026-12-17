module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Solvable

import Erdos1160.External.Burnside.Burnside
import Erdos1160.OrderSevenHundredFiftySix
import Erdos1160.OrderSevenHundredFiftySixNormal

/-!
# The Sylow seven action at order 1512
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem isSolvable_of_card_dvd_two_prime_powers1512 {G : Type*} [Group G] [Finite G]
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Nat.card G ∣ p ^ a * q ^ b) :
    Group.IsSolvable G := by
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨a', _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hc
  obtain ⟨b', _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact burnside_solvable he

/-- Every group of order 756 is solvable. -/
theorem isSolvable_of_card_order756 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 756) : Group.IsSolvable G := by
  obtain ⟨R, hRn, hR⟩ : ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 7 := by
    by_contra h
    exact order756_not_simple hG (isSimpleGroup_of_no_normal_seven_order756 hG h)
  let : R.Normal := hRn
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : IsCyclic R := isCyclic_of_prime_card hR
  have hQ : Nat.card (G ⧸ R) = 108 := by
    have h := R.card_mul_index
    rw [R.index_eq_card, hR, hG] at h
    omega
  refine (Group.isSolvable_iff_subgroup_quotient R).mpr ⟨inferInstance, ?_⟩
  apply isSolvable_of_card_dvd_two_prime_powers1512 Nat.prime_two Nat.prime_three (a := 2) (b := 3)
  simpa only [hQ] using (by decide : 108 ∣ 2 ^ 2 * 3 ^ 3)

/-- Every group of order dividing 42 is solvable. -/
theorem isSolvable_of_card_dvd_order42 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ∣ 42) : Group.IsSolvable G := by
  by_cases h7 : 7 ∣ Nat.card G
  · obtain ⟨m, hm⟩ := h7
    have hm6 : m ∣ 6 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp
      (hm ▸ (show Nat.card G ∣ 7 * 6 from hG))
    let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    let P : Sylow 7 G := default
    have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hm
      (fun hd => (by decide : ¬ 7 ∣ 6) (hd.trans hm6))
    have hdiv : Nat.card (Sylow 7 G) ∣ 6 := P.card_dvd_index.trans (hP.2.symm ▸ hm6)
    have hmod := card_sylow_modEq_one 7 G
    change Nat.card (Sylow 7 G) % 7 = 1 at hmod
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hdiv
    let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    refine (Group.isSolvable_iff_subgroup_quotient (P : Subgroup G)).mpr ⟨inferInstance, ?_⟩
    apply isSolvable_of_card_dvd_two_prime_powers1512 Nat.prime_two Nat.prime_three (a := 1) (b := 1)
    rw [← (P : Subgroup G).index_eq_card, hP.2]
    exact hm6
  · exact isSolvable_of_card_dvd_two_prime_powers1512 Nat.prime_two Nat.prime_three
      (a := 1) (b := 1) ((Nat.prime_seven.coprime_iff_not_dvd.mpr h7).symm.dvd_of_dvd_mul_left
        (show Nat.card G ∣ 7 * 6 from hG))

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]

/-- A Sylow seven subgroup at order 1512 has order seven. -/
theorem order1512_sylow_seven_card (hG : Nat.card G = 1512) (P : Sylow 7 G) : Nat.card P = 7 :=
  (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 216) hG (by decide)).1

private theorem order1512_seven_normalizer_card_mul_sylow (P : Sylow 7 G) :
    Nat.card (Subgroup.normalizer (P : Set G)) * Nat.card (Sylow 7 G) = Nat.card G := by
  rw [P.card_eq_index_normalizer, Subgroup.card_mul_index]

/-- The marked normalizer has order 42 in the 36-point Sylow action. -/
theorem order1512_seven_normalizer_card (hG : Nat.card G = 1512)
    (h36 : Nat.card (Sylow 7 G) = 36) (P : Sylow 7 G) :
    Nat.card (Subgroup.normalizer (P : Set G)) = 42 := by
  have h := order1512_seven_normalizer_card_mul_sylow P
  rw [h36, hG] at h
  omega

/-- The only Sylow seven subgroup fixed by the marked Sylow subgroup is itself. -/
theorem order1512_fixed_sylow_seven_eq (_hG : Nat.card G = 1512) (P Q : Sylow 7 G)
    (hfix : ∀ p : P, (p : G) • Q = Q) : Q = P := by
  let N := Subgroup.normalizer (Q : Set G)
  have hPN : (P : Subgroup G) ≤ N := fun p hp =>
    Sylow.smul_eq_iff_mem_normalizer.mp (hfix ⟨p, hp⟩)
  have hQN : (Q : Subgroup G) ≤ N := Subgroup.le_normalizer
  let Q' := Q.subtype hQN
  let : (Q' : Subgroup N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hQN).mpr le_rfl
  let : Unique (Sylow 7 N) := Q'.unique_of_normal inferInstance
  exact Sylow.subtype_injective (show Q.subtype hQN = P.subtype hPN from Subsingleton.elim _ _)

omit [Fact (Nat.Prime 7)] in
/-- All permutation representations of a nonsolvable order-1512 group are even. -/
theorem order1512_sign_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    (hG : Nat.card G = 1512) (hn : ¬ Group.IsSolvable G) (f : G →* Perm X) (g : G) :
    Perm.sign (f g) = 1 := by
  let s := Perm.sign.comp f
  by_contra hg
  have hle : Nat.card s.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using s.range.card_le_card_group
  have hne : Nat.card s.range ≠ 1 := by
    intro h
    have hm : s g ∈ s.range := ⟨g, rfl⟩
    rw [s.range.eq_bot_of_card_eq h, Subgroup.mem_bot] at hm
    exact hg hm
  have hpos : 0 < Nat.card s.range := Nat.card_pos
  have hr : Nat.card s.range = 2 := by omega
  have hk := s.ker.card_mul_index
  rw [Subgroup.index_ker s, hr, hG] at hk
  let : Group.IsSolvable s.ker := isSolvable_of_card_order756 (by omega)
  exact hn (Group.isSolvable_of_ker_le_range s.ker.subtype s (by simp))

/-- A radical-free group of order 1512 acts faithfully on 36 Sylow seven subgroups. -/
theorem order1512_radical_free_sylow_seven_faithful (hG : Nat.card G = 1512)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card (Sylow 7 G) = 36 ∧ Function.Injective (MulAction.toPermHom G (Sylow 7 G)) := by
  let P : Sylow 7 G := default
  let f := MulAction.toPermHom G (Sylow 7 G)
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm (Sylow 7 G) => u P) (MonoidHom.mem_ker.mp hg)
  have hPi : P.index = 216 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 216) hG (by decide)).2
  have hd : Nat.card (Sylow 7 G) ∣ 216 := hPi ▸ P.card_dvd_index
  have hcert : ∀ d : Fin 217, (d : ℕ) ∣ 216 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 8 ∨ (d : ℕ) = 36 := by decide +kernel
  have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨
      Nat.card (Sylow 7 G) = 36 :=
    hcert ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 7 G)
  rcases hcases with h | h | h
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hbot : (P : Subgroup G) = ⊥ := hrad P P.normal_of_subsingleton inferInstance
    have hc : Nat.card (P : Subgroup G) = 7 := order1512_sylow_seven_card hG P
    rw [hbot, Subgroup.card_bot] at hc
    omega
  · have hN : Nat.card N = 189 := by
      have hprod := order1512_seven_normalizer_card_mul_sylow P
      change Nat.card N * Nat.card (Sylow 7 G) = Nat.card G at hprod
      rw [h, hG] at hprod
      omega
    have hk : Nat.card f.ker ∣ 189 := hN ▸ Subgroup.card_dvd_of_le hle
    have hs := isSolvable_of_card_dvd_two_prime_powers1512 Nat.prime_three Nat.prime_seven
      (a := 3) (b := 1) hk
    have hf := (MonoidHom.ker_eq_bot_iff f).mp (hrad f.ker inferInstance hs)
    have he := Subgroup.card_dvd_of_injective f hf
    rw [Nat.card_perm, h, hG] at he
    exact ((by decide : ¬ 1512 ∣ (8 : ℕ).factorial) he).elim
  · have hk : Nat.card f.ker ∣ 42 :=
      order1512_seven_normalizer_card hG h P ▸ Subgroup.card_dvd_of_le hle
    exact ⟨h, (MonoidHom.ker_eq_bot_iff f).mp
      (hrad f.ker inferInstance (isSolvable_of_card_dvd_order42 hk))⟩

/-- The point stabilizer of the 36-point Sylow seven action is maximal. -/
theorem order1512_seven_normalizer_le_cases (h36 : Nat.card (Sylow 7 G) = 36)
    (P : Sylow 7 G) (M : Subgroup G) (hNM : Subgroup.normalizer (P : Set G) ≤ M) :
    M = Subgroup.normalizer (P : Set G) ∨ M = ⊤ := by
  let N := Subgroup.normalizer (P : Set G)
  have hPM : (P : Subgroup G) ≤ M := Subgroup.le_normalizer.trans hNM
  let P' := P.subtype hPM
  have hidx : N.index = 36 := P.card_eq_index_normalizer.symm.trans h36
  have hcount : Nat.card (Sylow 7 M) = N.relIndex M := by
    rw [P'.card_eq_index_normalizer]
    change (Subgroup.normalizer ((P : Subgroup G).subgroupOf M : Set M)).index = N.relIndex M
    exact congrArg Subgroup.index (Subgroup.subgroupOf_normalizer_eq hPM).symm
  have hd : N.relIndex M ∣ 36 := hidx ▸ Subgroup.relIndex_dvd_index_of_le hNM
  have hcert : ∀ d : Fin 37, (d : ℕ) ∣ 36 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 36 := by decide +kernel
  have hcases : N.relIndex M = 1 ∨ N.relIndex M = 36 :=
    hcert ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (hcount ▸ card_sylow_modEq_one 7 M)
  rcases hcases with h | h
  · exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp h) hNM)
  · have he := Subgroup.relIndex_mul_index hNM
    change N.relIndex M * M.index = N.index at he
    rw [h, hidx] at he
    exact Or.inr (Subgroup.index_eq_one.mp (by omega))

end Erdos1160

/-- info: 'Erdos1160.order1512_radical_free_sylow_seven_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1512_radical_free_sylow_seven_faithful

/-- info: 'Erdos1160.order1512_sign_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1512_sign_eq_one

/-- info: 'Erdos1160.order1512_seven_normalizer_le_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1512_seven_normalizer_le_cases
