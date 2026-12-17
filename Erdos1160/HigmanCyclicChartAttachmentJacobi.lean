module

public import Erdos1160.HigmanCyclicChartAttachmentBasics

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman.CyclicChartAttachment

private theorem secondClass_commutator_swap {G : Type*} [Group G] (a b : G) :
    secondClass (secondCommutator a b) = secondClass (secondCommutator b a) := by
  let R := SecondLayer G
  let q := QuotientGroup.mk' ((ThirdLayer G).subgroupOf R)
  change Additive.ofMul (q (secondCommutator a b)) = Additive.ofMul (q (secondCommutator b a))
  have h : secondCommutator a b = (secondCommutator b a)⁻¹ := Subtype.ext (commutatorElement_inv b a).symm
  rw [h, map_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using exponentTwoLayerQuotient_sq R (q (secondCommutator b a)))

theorem cyclicDiagonalRelators_jacobi {G : Type*} [Group G] {d k r : ℕ} (hk : r ≤ k)
    (hcent : ThirdLayer G ≤ center G) (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) (C : CyclicThirdLayerRelatorData d k) (x : Fin d → G)
    (hcoeff : ∀ p : Idx d, p.val.1 < p.val.2 →
      (C.coeff p).1 = w (secondClass (secondCommutator (x p.val.1) (x p.val.2))))
    (hAction : ∀ (i : Fin d) (a : SecondLayer G),
      cyclicActionValue e (diagonalCommutatorPairing hk i (w (secondClass a))) = ⁅(a : G), x i⁆) :
    jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (C.coeff p).1) = 0 := by
  funext t
  rcases t with ⟨⟨i, j, l⟩, ⟨hij, hjl⟩⟩
  have hil := hij.trans hjl
  change diagonalCommutatorPairing hk i (C.coeff ⟨(j, l), hjl.le⟩).1 +
    diagonalCommutatorPairing hk j (C.coeff ⟨(i, l), hil.le⟩).1 +
    diagonalCommutatorPairing hk l (C.coeff ⟨(i, j), hij.le⟩).1 = 0
  rw [hcoeff _ hjl, hcoeff _ hil, hcoeff _ hij, secondClass_commutator_swap (x i) (x l)]
  apply cyclicActionValue_injective e
  rw [cyclicActionValue_add, cyclicActionValue_add, cyclicActionValue_zero, hAction, hAction, hAction]
  exact thirdLayer_commutator_jacobi_of_central hcent (x i) (x j) (x l)


end Erdos1160.Higman.CyclicChartAttachment
