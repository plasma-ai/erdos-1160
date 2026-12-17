module

public import Erdos1160.HigmanSimsPairedClassFour
public import Erdos1160.HigmanSimsSelectedActualRecovery

/-!
# The class-four mixed coefficient comparison
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped BigOperators

/-- With a common marked quotient through weight three, the selected
weight-two inputs determine all mixed commutators in the marked third
strip. The coefficient group is the actual central weight-four subgroup. -/
theorem ordinarySimsClassFour_eq_of_selectedOrder
    {G H C : Type*} [Group G] [Group H] [Finite G] (hG : IsPGroup 2 G) {m n s r : ℕ}
    (x : Fin m → G) (y : Fin m → H) (hx : closure (Set.range x) = ⊤)
    (L : OrdinaryClassThreeQuotient G ≃* OrdinaryClassThreeQuotient H)
    (hl : ∀ i, L (QuotientGroup.mk' (OrdinaryFourthSubgroup G) (x i)) =
      QuotientGroup.mk' (OrdinaryFourthSubgroup H) (y i))
    (hclass : (⊤ : Subgroup H).lowerCentralSeries 4 = ⊥)
    (e : OrdinaryThirdSubgroup G ≃* OrdinaryThirdSubgroup H)
    (a₃ : Fin n → OrdinaryThirdSubgroup G) (b₃ : Fin n → OrdinaryThirdSubgroup H)
    (ha₃ : closure (Set.range a₃) = ⊤) (he : ∀ j, e (a₃ j) = b₃ j)
    (w : Fin n → FreeGroup (Fin m))
    (hword₀ : ∀ j, (a₃ j : G) = FreeGroup.lift x (w j))
    (hword₁ : ∀ j, (b₃ j : H) = FreeGroup.lift y (w j))
    (cword : Fin m → Fin n → List (Fin n × ℕ))
    (hc₀ : ∀ i j, inverseFirstStripCommutator (x i) (a₃ j) = PrimePresentation.evalPowerWord a₃ (cword i j))
    (hc₁ : ∀ i j, inverseFirstStripCommutator (y i) (b₃ j) = PrimePresentation.evalPowerWord b₃ (cword i j))
    {I : Type*} (core : Fin s → Fin m) (a b : I → Fin s) (hab : ∀ j, a j < b j)
    (B : Module.Basis I (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (x (core (a j))) (x (core (b j))))
    (order : I ≃ Fin r) (d : Fin s → ℕ) (hd : ∀ k, d k ≤ r)
    (horder : ∀ k j, k ≤ b j ↔ d k ≤ (order j).val)
    (coeff : H → C)
    (hcoords : Function.Injective fun z => (QuotientGroup.mk' (OrdinaryFourthSubgroup H) z, coeff z))
    (hselected : ∀ q : {q : Fin s × Fin r // d q.1 ≤ q.2.val},
      let j := order.symm q.val.2
      let v := simsComparisonCommutator
        (simsComparisonDerived_brackets (simsPairedLeft x y) (simsPairedLeft_surjective x y hx))
        (simsDerivedCommutator (simsPairedMark x y (core (a j)))⁻¹
          (simsPairedMark x y (core (b j)))⁻¹)⁻¹ (simsPairedMark x y (core q.val.1))⁻¹
      coeff (simsPairedStripRight x y v) = coeff (simsPairedStripLeft x y e v)) :
    Nat.card {q : Fin s × Fin r // d q.1 ≤ q.2.val} = ∑ k, (r - d k) ∧
      ∀ (z : SimsPairedGroup x y) (u : commutator (SimsPairedGroup x y)),
        let v := simsComparisonCommutator
          (simsComparisonDerived_brackets (simsPairedLeft x y) (simsPairedLeft_surjective x y hx)) u z
        simsPairedStripRight x y v = simsPairedStripLeft x y e v := by
  obtain ⟨hK, hmatch, h₀, h₁, hc⟩ :=
    simsClassFourPairedComparison x y L hl hclass e a₃ b₃ ha₃ he w hword₀ hword₁ cword hc₀ hc₁
  have hagree (v : SimsPairedThird x y)
      (hv : coeff (simsPairedStripRight x y v) = coeff (simsPairedStripLeft x y e v)) :
      simsPairedStripRight x y v = simsPairedStripLeft x y e v := by
    let q := QuotientGroup.mk' (OrdinaryFourthSubgroup H)
    have hq : q (simsPairedStripRight x y v / simsPairedStripLeft x y e v) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hmatch v)
    rw [map_div, div_eq_one] at hq
    exact hcoords (Prod.ext hq hv)
  exact ordinarySimsStripCoefficients_eq_of_selectedOrder (simsPairedLeft x y)
    (simsPairedLeft_surjective x y hx) hG (simsPairedStripLeft x y e) (simsPairedStripRight x y)
    hK hmatch (simsPairedMark x y) (simsPairedMark_closure_eq_top x y)
    (fun i => MulAut.conj (y i)) h₀ h₁ hc (simsPairedMark x y ∘ core) a b hab B hB
    order d hd horder (fun q => hagree _ (hselected q))

end Erdos1160.Higman
