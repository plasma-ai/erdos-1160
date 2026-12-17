module

public import Erdos1160.OrderOneHundredSixtyEightNormalizer
public import Erdos1160.SylowCore

/-!
# Eight Sylow seven subgroups in a group of order five hundred four

The action on the eight Sylow subgroups has kernel of order three or nine.
A faithful action would embed a normalizer of order sixty-three into the
normalizer of an order-seven subgroup on eight letters.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- A Sylow seven subgroup of index dividing seventy-two has one, eight,
or thirty-six conjugates. -/
theorem card_sylow_seven_cases_of_index_dvd_seventy_two {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (P : Sylow 7 G) (hi : P.index ∣ 72) :
    Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨ Nat.card (Sylow 7 G) = 36 := by
  have hd := P.card_dvd_index.trans hi
  have hc : ∀ n : Fin 73, (n : ℕ) ∣ 72 → (n : ℕ) ≡ 1 [MOD 7] →
      (n : ℕ) = 1 ∨ (n : ℕ) = 8 ∨ (n : ℕ) = 36 := by
    decide +kernel
  exact hc ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 7 G)

/-- The Sylow seven count at order 504 is one, eight, or thirty-six. -/
theorem card_sylow_seven_order_five_hundred_four_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 504) :
    Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨ Nat.card (Sylow 7 G) = 36 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hi : P.index = 72 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).2
  exact card_sylow_seven_cases_of_index_dvd_seventy_two P (hi ▸ dvd_rfl)

/-- A unique Sylow seven subgroup of a group of order 504 is normal and
has order seven. -/
theorem exists_normal_seven_of_order_five_hundred_four_of_card_sylow_eq_one
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 504)
    (hSylow : Nat.card (Sylow 7 G) = 1) : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 7 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hSylow.le
  exact ⟨P, P.normal_of_subsingleton,
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1⟩

/-- A group of order 504 with eight Sylow seven subgroups has a normal
subgroup of order three or nine. -/
theorem exists_normal_order_three_or_nine_of_card_sylow_seven_eq_eight
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 504)
    (hSylow : Nat.card (Sylow 7 G) = 8) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 3 ∨ Nat.card N = 9) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hcard (Q : Sylow 7 G) : Nat.card Q = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 72) hG (by decide)).1
  let u := MulAction.toPermHom G (Sylow 7 G)
  have hker_le (Q : Sylow 7 G) : u.ker ≤ Subgroup.normalizer (Q : Set G) := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 7 G) => v Q) (MonoidHom.mem_ker.mp hx)
  have hnot : ¬ 7 ∣ Nat.card u.ker := by
    intro hdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := u.ker) 7 hdvd
    let R : Subgroup G := Subgroup.zpowers (x : G)
    have hRcard : Nat.card R = 7 := (Nat.card_zpowers (x : G)).trans ((Subgroup.orderOf_coe x).trans hx)
    have hRP : IsPGroup 7 R := IsPGroup.of_card (n := 1) hRcard
    have hR_eq (Q : Sylow 7 G) : R = Q := by
      have hle : R ≤ Subgroup.normalizer (Q : Set G) :=
        (Subgroup.zpowers_le.mpr x.property).trans (hker_le Q)
      have hi := hRP.inf_normalizer_sylow Q
      rw [inf_eq_left.mpr hle, eq_comm, inf_eq_left] at hi
      exact Subgroup.eq_of_le_of_card_ge hi (hRcard.trans (hcard Q).symm).ge
    let : Subsingleton (Sylow 7 G) := ⟨fun Q Q' => Sylow.ext ((hR_eq Q).symm.trans (hR_eq Q'))⟩
    have hle : Nat.card (Sylow 7 G) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  let L := Subgroup.normalizer (P : Set G)
  have hL : Nat.card L = 63 := by
    have h := L.card_mul_index
    change Nat.card L * (Subgroup.normalizer (P : Set G)).index = Nat.card G at h
    rw [← P.card_eq_index_normalizer, hSylow, hG] at h
    omega
  have hd : Nat.card u.ker ∣ 63 := hL ▸ Subgroup.card_dvd_of_le (hker_le P)
  have hn : Nat.card u.ker ≠ 1 := by
    intro hone
    let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin (Sylow 7 G)).trans (finCongr hSylow)
    let f := e.permCongrHom.toMonoidHom.comp u
    have hu : Function.Injective u := (MonoidHom.ker_eq_bot_iff u).mp (u.ker.eq_bot_of_card_eq hone)
    have hf : Function.Injective f := e.permCongrHom.injective.comp hu
    let C := (P : Subgroup G).map f
    have hC : Nat.card C = 7 := (Subgroup.card_map_of_injective hf).trans (hcard P)
    have hle : L.map f ≤ Subgroup.normalizer (C : Set (Perm (Fin 8))) :=
      Subgroup.le_normalizer_map f
    have hbound : Nat.card (L.map f) ≤ 42 :=
      (Subgroup.card_le_of_le hle).trans (card_normalizer_order_seven_perm_eight_le C hC)
    rw [Subgroup.card_map_of_injective hf, hL] at hbound
    omega
  have hc : ∀ n : Fin 64, (n : ℕ) ∣ 63 → ¬ 7 ∣ (n : ℕ) → (n : ℕ) ≠ 1 →
      (n : ℕ) = 3 ∨ (n : ℕ) = 9 := by
    decide +kernel
  exact ⟨u.ker, inferInstance, hc ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hnot hn⟩

/--
info: 'Erdos1160.exists_normal_order_three_or_nine_of_card_sylow_seven_eq_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_order_three_or_nine_of_card_sylow_seven_eq_eight

end Erdos1160
