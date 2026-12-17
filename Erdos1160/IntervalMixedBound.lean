module

public import Erdos1160.IntervalMixedGeneration
public import Erdos1160.IntervalCharacterMoments

import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Counting simple groups with generators of different prime orders

Use the action of degree at most `d` when the first element suffices.
If a second element is needed, the first subgroup gives another action.
We can then use the better of the two degree bounds.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.SylowPartners

open SeedThirteen SeedFifteen

def Degree (n s d : ℕ) : Prop :=
  s.Prime ∧ (SylowDegreeTest n s d ∨
    (n = s ^ 2 * (n / s ^ 2) ∧ ¬ s ∣ n / s ^ 2 ∧ 1 < n / s ^ 2 ∧
      PrimeSquareDegreeTest n s (n / s ^ 2) d) ∨
    (2 < n ∧ 2 ∣ n ∧ n = s * (n / s) ∧ ¬ s ∣ n / s ∧
      ∀ i ∈ socleFactoredDivisors (n / s), primeSylowIncidenceConditions 10 n s i →
        d < i → characterAtCount n s i → ¬ momentAtCount n s i))

noncomputable instance (n s d : ℕ) : Decidable (Degree n s d) := by
  unfold Degree
  infer_instance

theorem embedding {n s d : ℕ} (h : Degree n s d) (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = n) : ∃ f : G →* Perm (Fin d), Function.Injective f := by
  obtain ⟨hs, h | ⟨hn, hm, hm₁, ht⟩ | ⟨hn, h₂, he, hna, hi⟩⟩ := h
  · exact exists_embedding_of_sylow_degree_test hs hG h
  · exact exists_embedding_of_prime_square_degree_test hs hG hn hm hm₁ ht
  let : Fact s.Prime := ⟨hs⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hv
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
    have hv := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h₂)
    rw [hG] at hv
    omega
  let P : Sylow s G := default
  obtain ⟨_, _, hr, hc⟩ := actual_incidence_conditions 10 hn hG he hna hns P
  rw [socleFactoredDivisors_eq] at hi
  have hd : Nat.card (Sylow s G) ≤ d := by
    by_contra! hlt
    exact hi _ hr hc hlt (characterAtCount_of_simple hn h₂ he hna hG hns)
      (momentAtCount_of_simple hn h₂ he hna hG hns)
  have hpos := hc.1
  rw [P.card_eq_index_normalizer] at hd hpos
  have ht : normalizer (P : Set G) ≠ ⊤ := fun he => by rw [he, index_top] at hpos; omega
  exact exists_embedding_perm_of_le hd (exists_embedding_of_simple_subgroup_index _ ht rfl)

/-- Simple groups admitting a faithful action on `d` points. -/
def Admits (d : ℕ) (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ f : G →* Perm (Fin d), Function.Injective f

/-- Charge the two generated models at degrees `d` and `e`. The remaining groups
have an action on `f` points and cost at most `c` in total. -/
def Stage (n d p a q r e f b c : ℕ) : Prop :=
  p.Prime ∧ 0 < a ∧ q.Prime ∧ q ≠ p ∧ q ∣ n ∧ r.Prime ∧ r ∣ n ∧
    n = p ^ a * (n / p ^ a) ∧ ¬ p ∣ n / p ^ a ∧ 1 < n / p ^ a ∧
    Step n p (n / p ^ a) q r d e f ∧ a ≤ d.factorial.factorization p ∧
    a ≤ e.factorial.factorization p ∧ price p a q 1 d + price p a q r e + c ≤ b

instance (n d p a q r e f b c : ℕ) : Decidable (Stage n d p a q r e f b c) := by
  unfold Stage
  infer_instance

theorem stage_le {n d p a q r e f b c : ℕ} (h : Stage n d p a q r e f b c)
    (hrest : gWith (Admits f) n ≤ c) : gWith (Admits d) n ≤ b := by
  obtain ⟨hp, ha, hq, hqp, hqn, hr, hrn, hn, hm, hm₁, ht, h₁, h₂, hle⟩ := h
  have hu := gWith_le_add_of_order_cover (n := n)
    (P := fun G => Model p a q 1 d G ∨ Model p a q r e G) (fun _ _ h => h)
  refine le_trans (gWith_le_add_of_order_cover ?_) ((Nat.add_le_add
    (hu.trans (Nat.add_le_add (model_le hp hq (Or.inl rfl) h₁)
      (model_le hp hq (Or.inr hr) h₂))) hrest).trans hle)
  rintro G hG ⟨hi, hf⟩
  let : IsSimpleGroup G := hi
  rcases models_or_small hp ha hq hqp hqn hr hrn hn hm hm₁ ht G hG hf with hx | hy | hz
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr hy)
  · exact Or.inr ⟨hi, hz⟩

theorem degree_zero {n : ℕ} (hn : 1 < n) : gWith (Admits 0) n ≤ 0 := by
  change (classesWith (Admits 0) n).ncard ≤ 0
  have h : classesWith (Admits 0) n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G, ⟨hG, _, f, hf⟩, rfl⟩
    have hd := Subgroup.card_dvd_of_injective f hf
    rw [hG, Nat.card_perm, Nat.card_fin, Nat.factorial_zero] at hd
    exact hn.not_ge (Nat.le_of_dvd (by decide) hd)
  simp [h]

theorem simple_le_of_stages {n s d b : ℕ} (hd : Degree n s d)
    (h : gWith (Admits d) n ≤ b) : gWith (fun G => IsSimpleGroup G) n ≤ b := by
  refine (Higman.gWith_le_of_order_cover ?_).trans h
  intro G hG hi
  let : IsSimpleGroup G := hi
  exact ⟨hi, embedding hd G hG⟩

/-- One stage suffices when there is no residual action of positive degree. -/
def Check (n s d p a q r e b : ℕ) : Prop :=
  1 < n ∧ Degree n s d ∧ Stage n d p a q r e 0 b 0

noncomputable instance (n s d p a q r e b : ℕ) : Decidable (Check n s d p a q r e b) := by
  unfold Check
  infer_instance

theorem simple_le {n s d p a q r e b : ℕ} (h : Check n s d p a q r e b) :
    gWith (fun G => IsSimpleGroup G) n ≤ b :=
  simple_le_of_stages h.2.1 (stage_le h.2.2 (degree_zero h.1))

end Erdos1160.SylowPartners

/-- info: 'Erdos1160.SylowPartners.simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowPartners.simple_le
