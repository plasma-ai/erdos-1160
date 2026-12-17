module

public import Erdos1160.Order1512Sylow
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Equiv

namespace Erdos1160

theorem isSolvable_of_card_dvd_756 {G : Type*} [Group G] [Finite G]
    (h : Nat.card G ∣ 756) : Group.IsSolvable G := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  let : NeZero k := ⟨hk0⟩
  let : Group.IsSolvable (G × Multiplicative (ZMod k)) :=
    isSolvable_of_card_order756 (by
      rw [Nat.card_prod, show Nat.card (Multiplicative (ZMod k)) = k from Nat.card_zmod k]
      exact hk.symm)
  exact Group.isSolvable_of_surjective (f := MonoidHom.fst G (Multiplicative (ZMod k)))
    (fun g => ⟨(g, 1), rfl⟩)

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]

/-- A Sylow seven subgroup at order 3024 has order seven. -/
theorem order3024_sylow_seven_card (hG : Nat.card G = 3024) (P : Sylow 7 G) : Nat.card P = 7 :=
  (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 432) hG (by decide)).1

private theorem order3024_seven_normalizer_card_mul_sylow (P : Sylow 7 G) :
    Nat.card (Subgroup.normalizer (P : Set G)) * Nat.card (Sylow 7 G) = Nat.card G := by
  rw [P.card_eq_index_normalizer, Subgroup.card_mul_index]

/-- The marked normalizer has order 84 in the 36-point Sylow action. -/
theorem order3024_seven_normalizer_card (hG : Nat.card G = 3024)
    (h36 : Nat.card (Sylow 7 G) = 36) (P : Sylow 7 G) :
    Nat.card (Subgroup.normalizer (P : Set G)) = 84 := by
  have h := order3024_seven_normalizer_card_mul_sylow P
  rw [h36, hG] at h
  omega

/-- The only Sylow seven subgroup fixed by the marked Sylow subgroup is itself. -/
theorem order3024_fixed_sylow_seven_eq (_hG : Nat.card G = 3024) (P Q : Sylow 7 G)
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

/-- A radical-free group of order 3024 acts faithfully on 36 Sylow seven subgroups. -/
theorem order3024_radical_free_sylow_seven_faithful (hG : Nat.card G = 3024)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card (Sylow 7 G) = 36 ∧ Function.Injective (MulAction.toPermHom G (Sylow 7 G)) := by
  let P : Sylow 7 G := default
  let f := MulAction.toPermHom G (Sylow 7 G)
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm (Sylow 7 G) => u P) (MonoidHom.mem_ker.mp hg)
  have hPi : P.index = 432 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 432) hG (by decide)).2
  have hd : Nat.card (Sylow 7 G) ∣ 432 := hPi ▸ P.card_dvd_index
  have hcert : ∀ d : Fin 433, (d : ℕ) ∣ 432 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 8 ∨ (d : ℕ) = 36 := by decide +kernel
  have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨
      Nat.card (Sylow 7 G) = 36 :=
    hcert ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 7 G)
  rcases hcases with h | h | h
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hbot : (P : Subgroup G) = ⊥ := hrad P P.normal_of_subsingleton inferInstance
    have hc : Nat.card (P : Subgroup G) = 7 := order3024_sylow_seven_card hG P
    rw [hbot, Subgroup.card_bot] at hc
    omega
  · have hN : Nat.card N = 378 := by
      have hprod := order3024_seven_normalizer_card_mul_sylow P
      change Nat.card N * Nat.card (Sylow 7 G) = Nat.card G at hprod
      rw [h, hG] at hprod
      omega
    have hk : Nat.card f.ker ∣ 378 := hN ▸ Subgroup.card_dvd_of_le hle
    have hs := isSolvable_of_card_dvd_756 (hk.trans (by decide))
    have hf := (MonoidHom.ker_eq_bot_iff f).mp (hrad f.ker inferInstance hs)
    have he := Subgroup.card_dvd_of_injective f hf
    rw [Nat.card_perm, h, hG] at he
    exact ((by decide : ¬ 3024 ∣ (8 : ℕ).factorial) he).elim
  · have hk : Nat.card f.ker ∣ 84 :=
      order3024_seven_normalizer_card hG h P ▸ Subgroup.card_dvd_of_le hle
    exact ⟨h, (MonoidHom.ker_eq_bot_iff f).mp
      (hrad f.ker inferInstance (isSolvable_of_card_dvd_756 (hk.trans (by decide))))⟩

end Erdos1160
