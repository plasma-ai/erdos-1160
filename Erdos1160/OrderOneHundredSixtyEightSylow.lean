module

public import Erdos1160.SylowCore

/-!
# The Sylow seven action at order one hundred sixty-eight

The number of Sylow seven subgroups is one or eight. In the second case,
the action kernel has order one or three.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- A Sylow seven subgroup of index dividing twenty-four has one or eight conjugates. -/
theorem card_sylow_seven_eq_one_or_eight {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (P : Sylow 7 G) (hindex : P.index ∣ 24) :
    Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
  have hd := P.card_dvd_index.trans hindex
  have hb := Nat.le_of_dvd (by decide : 0 < 24) hd
  have hm := card_sylow_modEq_one 7 G
  change Nat.card (Sylow 7 G) % 7 = 1 at hm
  have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨
      Nat.card (Sylow 7 G) = 15 ∨ Nat.card (Sylow 7 G) = 22 := by omega
  rcases hcases with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hd
    exact ((by decide : ¬ 15 ∣ 24) hd).elim
  · rw [h] at hd
    exact ((by decide : ¬ 22 ∣ 24) hd).elim

/-- At order one hundred sixty-eight there is a normal subgroup of order seven
or three, or the action on eight Sylow seven subgroups is faithful. -/
theorem order_one_hundred_sixty_eight_sylow_cases_with_transitive_action
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 168) :
    (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 7) ∨
      (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3) ∨
      (Nat.card (Sylow 7 G) = 8 ∧ ∃ f : G →* Perm (Fin 8), Function.Injective f ∧
        ∀ a b : Fin 8, ∃ t : G, f t a = b) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  have hcard (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 24 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 24) hG (by decide)
  rcases card_sylow_seven_eq_one_or_eight P ((hcard P).2 ▸ dvd_rfl) with hc | hc
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hcard P).1⟩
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
    have hRP : IsPGroup 7 R := IsPGroup.of_card (by simpa using hRcard : Nat.card R = 7 ^ 1)
    have hR_eq (Q : Sylow 7 G) : R = Q := by
      have hle : R ≤ Subgroup.normalizer (Q : Set G) :=
        (Subgroup.zpowers_le.mpr x.property).trans (hker_le Q)
      have hi := hRP.inf_normalizer_sylow Q
      rw [inf_eq_left.mpr hle, eq_comm, inf_eq_left] at hi
      exact Subgroup.eq_of_le_of_card_ge hi (hRcard.trans (hcard Q).1.symm).ge
    let : Subsingleton (Sylow 7 G) := ⟨fun Q Q' => Sylow.ext ((hR_eq Q).symm.trans (hR_eq Q'))⟩
    have hn := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 7 G))
    omega
  have hNcard : Nat.card (Subgroup.normalizer (P : Set G)) = 21 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKdvd : Nat.card u.ker ∣ 21 := hNcard ▸ Subgroup.card_dvd_of_le (hker_le P)
  have hK : Nat.card u.ker = 1 ∨ Nat.card u.ker = 3 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 21) hKdvd
    interval_cases h : Nat.card u.ker
    all_goals norm_num [h] at *
  rcases hK with hK | hK
  · let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin (Sylow 7 G)).trans (finCongr hc)
    let f := e.permCongrHom.toMonoidHom.comp u
    have hu : Function.Injective u := (MonoidHom.ker_eq_bot_iff u).mp (u.ker.eq_bot_of_card_eq hK)
    refine Or.inr (Or.inr ⟨hc, f, e.permCongrHom.injective.comp hu, ?_⟩)
    intro a b
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G (e.symm a) (e.symm b)
    exact ⟨t, (congrArg e ht).trans (e.apply_symm_apply b)⟩
  · exact Or.inr (Or.inl ⟨u.ker, inferInstance, hK⟩)

/-- At order 168 the faithful case gives an embedding on the eight Sylow seven subgroups. -/
theorem order_one_hundred_sixty_eight_sylow_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 168) : (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 7) ∨
      (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3) ∨
      (Nat.card (Sylow 7 G) = 8 ∧ ∃ f : G →* Perm (Fin 8), Function.Injective f) := by
  rcases order_one_hundred_sixty_eight_sylow_cases_with_transitive_action hG with h | h | ⟨hc, f, hf, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hc, f, hf⟩)

/-- info: 'Erdos1160.order_one_hundred_sixty_eight_sylow_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_one_hundred_sixty_eight_sylow_cases

end Erdos1160
