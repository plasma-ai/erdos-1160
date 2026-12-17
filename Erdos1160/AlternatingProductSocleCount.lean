module

public import Erdos1160.AlternatingSimpleOuterCount
public import Erdos1160.RadicalFreeSimpleTypeCensus
import Erdos1160.SmallValues

/-!
# Radical-free groups with alternating socle factors
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A specified list of alternating component orders has at most one
tuple of component types. Only the outer subgroup count remains. -/
theorem gWith_alternating_socle_profile_le {k n : ℕ} (s : Fin k → ℕ)
    (hn : 0 < n) (hd : (∏ i, s i) ∣ n) :
    gWith (HasProductSocleProfile IsAlternatingSimpleType s) n ≤
      n ^ (2 * (n / ∏ i, s i).primeFactorsList.length + 2 * k) := by
  have h := gWith_product_socle_profile_le IsAlternatingSimpleType
    (fun _ => isSimpleGroup_of_alternating_simple_type)
    (fun _ => not_isMulCommutative_of_alternating_simple_type)
    (fun _ => card_outer_le_sq_of_alternating_simple_type)
    (fun _ hG => (by decide : 4 ≤ 60).trans (card_ge_sixty_of_alternating_simple_type hG)) s hn hd
  have htypes : (∏ i, gWith IsAlternatingSimpleType (s i)) ≤ 1 := by
    simpa using prod_le_prod (s := univ) (g := fun _ : Fin k => 1)
      (fun i _ => gWith_alternating_simple_type_le_one (s i))
  exact h.trans ((Nat.mul_le_mul_right _ htypes).trans_eq (Nat.one_mul _))

/-- A radical-free group with a positive number of alternating socle factors. -/
def HasAlternatingProductSocle (G : FiniteGrp.{0}) : Prop :=
  ∃ k : ℕ, ∃ s : Fin (k + 1) → ℕ, HasProductSocleProfile IsAlternatingSimpleType s G

/-- Sum all positive alternating socle profiles at the given order. -/
theorem gWith_alternating_product_socle_le (n : ℕ) (hn : 0 < n) :
    gWith HasAlternatingProductSocle n ≤ n ^ (2 * n.primeFactorsList.length) := by
  by_cases h1 : n = 1
  · subst n
    have hc : gWith HasAlternatingProductSocle 1 ≤ g 1 :=
      Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite 1)
    simpa [g_one] using hc
  have hn1 : 1 < n := by omega
  apply gWith_le_of_simple_socle_type_census hn1
    (fun _ => isSimpleGroup_of_alternating_simple_type)
    (fun _ => not_isMulCommutative_of_alternating_simple_type)
    (fun _ => card_outer_le_sq_of_alternating_simple_type)
  · intro d
    have hc := gWith_alternating_simple_type_le_one d
    cases d with
    | zero => simpa using hc
    | succ d => exact hc.trans (Nat.one_le_pow _ _ (by omega))
  · rintro G hG ⟨k, s, hprofile⟩
    obtain ⟨F, hF, hrad, ⟨e⟩⟩ := hprofile
    have hcard : Nat.card (socle G) = ∏ i, s i := by
      rw [Nat.card_congr e.toEquiv, Nat.card_pi]
      exact prod_congr rfl fun i _ => (hF i).1
    have hd : (∏ i, s i) ∣ n := hG ▸ hcard ▸ (socle G).card_subgroup_dvd_card
    refine ⟨k + 1, s, by omega, ?_, hd, F, hF, hrad, ⟨e⟩⟩
    intro i
    exact ⟨(hF i).1 ▸ Nat.card_pos, Nat.le_of_dvd hn ((dvd_prod_of_mem s (mem_univ i)).trans hd)⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_alternating_product_socle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternating_product_socle_le
