module

public import Erdos1160.KleinExclusions

/-!
# Testing odd character degrees against a self-centralizing Sylow subgroup

A nonprincipal degree coprime to the Sylow prime must occur in the complete
rows. We can therefore remove forbidden degrees before testing the three
signed degrees on the involution section.
-/

@[expose] public section

open Finset Erdos1160.CharacterRows Erdos1160.SeedFifteen

namespace Erdos1160.Klein

theorem zero_of_missing_degrees {n m p a t k : ℕ} (hp : p.Prime) (hm : 1 < m)
    (ho : ¬ 2 ∣ m) (hn : n = 4 * m) (he : n = p * a) (hna : ¬ p ∣ a)
    (hs : ForcesSelf n p a t) (ht : 0 < t) (hk : k * t = p - 1) (hk' : 0 < k)
    (B : Finset ℕ) (hb : ∀ d ∈ B, ¬ p ∣ d)
    (hrow : containsDegree (degreeTable n) n p t k B = false)
    (hsec : sectionTest m (fun _ d => decide (d ∉ B)) = false) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  classical
  have hgt : 2 < n := by omega
  have h₂ : 2 ∣ n := by omega
  apply simple_count_zero_of_false hgt h₂
  intro G _ _ _ hG hns
  let : Fact p.Prime := ⟨hp⟩
  have rows := complete_rows hgt h₂ he hna hG hns hs
  have hd (χ : Irr G) (hne : χ ≠ Irr.one) : χ.degreeNat ∉ B := by
    intro hx
    exact Bool.false_ne_true (hrow.symm.trans (rows.containsDegree ht hk hk' (degree_sum hG)
      degree_one (degree_mem hG h₂ hns) (Or.inr ⟨χ, hne, hb _ hx, hx⟩)))
  have h := possible_of_simple hm ho (hG.trans hn) hns (fun _ d => decide (d ∉ B))
    (fun _ _ _ _ _ χ hne _ => decide_eq_true (hd χ hne))
  exact Bool.false_ne_true (hsec.symm.trans h.test)

end Erdos1160.Klein

/-- info: 'Erdos1160.Klein.zero_of_missing_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Klein.zero_of_missing_degrees
