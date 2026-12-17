module

public import Erdos1160.FixedProductSocleCount

import all Erdos1160.OddExtensionFibers

/-!
# Isomorphism classes of simple factors with prescribed orders
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A radical-free group whose socle is a product of allowed factors with
the specified component orders. -/
def HasProductSocleProfile {k : ℕ} (A : FiniteGrp.{0} → Prop) (s : Fin k → ℕ)
    (G : FiniteGrp.{0}) : Prop :=
  ∃ F : Fin k → FiniteGrp.{0}, (∀ i, Nat.card (F i) = s i ∧ A (F i)) ∧
    HasRadicalFreeSocleType (∀ i, F i) G

/-- Choose a representative for each simple isomorphism class at each
component order and apply the fixed-product bound once per tuple. -/
theorem gWith_product_socle_profile_le {k n : ℕ} (A : FiniteGrp.{0} → Prop)
    (hSimple : ∀ H, A H → IsSimpleGroup H)
    (hNonabelian : ∀ H, A H → ¬ IsMulCommutative H)
    (hOuter : ∀ H, A H → Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hSize : ∀ H, A H → 4 ≤ Nat.card H)
    (s : Fin k → ℕ) (hn : 0 < n) (hd : (∏ i, s i) ∣ n) :
    gWith (HasProductSocleProfile A s) n ≤ (∏ i, gWith A (s i)) *
      n ^ (2 * (n / ∏ i, s i).primeFactorsList.length + 2 * k) := by
  classical
  let C (i : Fin k) := classesWith A (s i)
  let : ∀ i, Finite (C i) := fun i => classesWith_finite A (s i)
  let : ∀ i, Fintype (C i) := fun i => Fintype.ofFinite (C i)
  have hrep (i : Fin k) (x : C i) :
      ∃ H : FiniteGrp.{0}, Nat.card H = s i ∧ A H ∧ cls H = x.val := by
    obtain ⟨H, ⟨hcard, hA⟩, hcls⟩ := x.property
    exact ⟨H, hcard, hA, hcls⟩
  let M (i : Fin k) (x : C i) := (hrep i x).choose
  let P (x : ∀ i, C i) := HasRadicalFreeSocleType (∀ i, M i (x i))
  have hcover : gWith (HasProductSocleProfile A s) n ≤ ∑ x, gWith (P x) n := by
    apply gWith_le_sum_of_cover
    rintro G _ ⟨F, hF, hrad, ⟨e⟩⟩
    let x (i : Fin k) : C i := ⟨cls (F i), F i, hF i, rfl⟩
    have he (i : Fin k) : Nonempty (F i ≃* M i (x i)) := by
      apply (cls_eq_iff _ _).mp
      exact (hrep i (x i)).choose_spec.2.2.symm
    exact ⟨x, hrad, ⟨e.trans (MulEquiv.piCongrRight fun i => (he i).some)⟩⟩
  calc
    _ ≤ ∑ x, gWith (P x) n := hcover
    _ ≤ ∑ _ : (∀ i, C i), n ^ (2 * (n / ∏ i, s i).primeFactorsList.length + 2 * k) := by
      apply sum_le_sum
      intro x _
      let F (i : Fin k) : Type := M i (x i)
      have hA (i : Fin k) : A (M i (x i)) := (hrep i (x i)).choose_spec.2.1
      let : ∀ i, IsSimpleGroup (F i) := fun i => hSimple _ (hA i)
      have hcard : Nat.card (∀ i, F i) = ∏ i, s i := by
        rw [Nat.card_pi]
        exact prod_congr rfl fun i _ => (hrep i (x i)).choose_spec.1
      have h₄ : 4 ^ Nat.card (Fin k) ≤ Nat.card (∀ i, F i) := by
        rw [Nat.card_fin, Nat.card_pi]
        calc
          _ = ∏ _ : Fin k, (4 : ℕ) := by simp
          _ ≤ _ := prod_le_prod fun i _ => hSize _ (hA i)
      have h := gWith_radical_free_of_product_socle_le F (fun i => hNonabelian _ (hA i))
        (fun i => hOuter _ (hA i)) h₄ n hn (by rwa [hcard])
      simpa only [hcard, Nat.card_fin] using h
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card, Nat.card_pi]
      rfl

end Erdos1160

/-- info: 'Erdos1160.gWith_product_socle_profile_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_product_socle_profile_le
