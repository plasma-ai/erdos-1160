module

public import Erdos1160.FourSylowThree

/-!
# The Sylow five action at order one hundred eighty

The Sylow five count is one, six, or thirty-six. The action on six Sylow
five subgroups is transitive, and its kernel has order dividing six.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- At order one hundred eighty there is a normal subgroup of order five,
there are thirty-six Sylow five subgroups, or the action on the six Sylow
five subgroups has kernel of order one, two, three, or six. -/
theorem order_one_hundred_eighty_sylow_five_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 180) : (∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5) ∨
      Nat.card (Sylow 5 G) = 36 ∨
      (∃ f : G →* Perm (Fin 6), (∀ i j, ∃ g : G, f g i = j) ∧
        (Nat.card f.ker = 1 ∨ Nat.card f.ker = 2 ∨ Nat.card f.ker = 3 ∨ Nat.card f.ker = 6)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := Classical.choice inferInstance
  have hP (Q : Sylow 5 G) : Nat.card Q = 5 ∧ Q.index = 36 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 36) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 36 := (hP P).2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 5 G
  have hb := Nat.le_of_dvd (by decide : 0 < 36) hd
  have hcases : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 36 ∨
      Nat.card (Sylow 5 G) = 6 := by
    interval_cases h : Nat.card (Sylow 5 G)
    all_goals norm_num [h, Nat.ModEq] at *
  rcases hcases with h | h | h
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · exact Or.inr (Or.inl h)
  let u := MulAction.toPermHom G (Sylow 5 G)
  let e : Sylow 5 G ≃ Fin 6 := (Finite.equivFin (Sylow 5 G)).trans (finCongr h)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have htrans (i j : Fin 6) : ∃ g : G, f g i = j := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e.symm i) (e.symm j)
    refine ⟨g, ?_⟩
    change e (g • e.symm i) = j
    rw [hg, e.apply_symm_apply]
  have hker_le : u.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 5 G) => v P) (MonoidHom.mem_ker.mp hg)
  have hNcard : Nat.card (Subgroup.normalizer (P : Set G)) = 30 := by
    have he := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, h, hG] at he
    omega
  have hKdvd : Nat.card u.ker ∣ 30 := hNcard ▸ Subgroup.card_dvd_of_le hker_le
  have hKnd : ¬ 5 ∣ Nat.card u.ker := not_dvd_card_sylow_action_ker_of_card_eq_prime
    (fun Q => (hP Q).1) (by rw [h]; decide)
  have hK : Nat.card u.ker = 1 ∨ Nat.card u.ker = 2 ∨ Nat.card u.ker = 3 ∨ Nat.card u.ker = 6 := by
    have hKle := Nat.le_of_dvd (by decide : 0 < 30) hKdvd
    interval_cases he : Nat.card u.ker
    all_goals norm_num [he] at *
  exact Or.inr (Or.inr ⟨f, htrans, hker ▸ hK⟩)

/-- info: 'Erdos1160.order_one_hundred_eighty_sylow_five_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_one_hundred_eighty_sylow_five_cases

end Erdos1160
