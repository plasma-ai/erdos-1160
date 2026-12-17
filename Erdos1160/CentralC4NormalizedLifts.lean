module

public import Erdos1160.BinaryC4Pairing
public import Erdos1160.CentralQuotientCommutator
public import Erdos1160.CentralSquareNormalize
public import Erdos1160.RankTwoGroup

/-!
# Generator lifts for a central first layer with one cyclic factor of order four
-/

@[expose] public section

open LinearMap (BilinForm)
open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G T : Type*} [Group G] [Group T]

local notation "P₂" => exponentTwoLayer (⊤ : Subgroup G)

theorem commutator_mem_exponentTwoLayer_top (a b : G) : ⁅a, b⁆ ∈ P₂ :=
  (show ⁅(⊤ : Subgroup G), ⊤⁆ ≤ P₂ from le_sup_left)
    (commutator_mem_commutator (mem_top a) (mem_top b))

/-- Take the even bit of the cyclic coordinate of the commutator of two quotient lifts. -/
def binaryC4CommutatorForm {d : ℕ} (hR : P₂ ≤ center G)
    (eR : P₂ ≃* (Multiplicative (ZMod 4) × T))
    (e : (G ⧸ P₂) ≃* Multiplicative (Fin d → ZMod 2)) :
    BilinForm (ZMod 2) (Fin d → ZMod 2) :=
  binaryC4BilinForm e (centralQuotientCommutator hR
    (show ⁅(⊤ : Subgroup G), ⊤⁆ ≤ P₂ from le_sup_left)
    ((MonoidHom.fst _ _).comp eR.toMonoidHom))

theorem binaryC4CommutatorForm_isAlt {d : ℕ} (hR : P₂ ≤ center G)
    (eR : P₂ ≃* (Multiplicative (ZMod 4) × T))
    (e : (G ⧸ P₂) ≃* Multiplicative (Fin d → ZMod 2)) :
    (binaryC4CommutatorForm hR eR e).IsAlt :=
  binaryC4BilinForm_isAlt _ _ (centralQuotientCommutator_self _ _ _)

theorem binaryC4CommutatorForm_coord {d : ℕ} (hR : P₂ ≤ center G)
    (eR : P₂ ≃* (Multiplicative (ZMod 4) × T))
    (e : (G ⧸ P₂) ≃* Multiplicative (Fin d → ZMod 2)) (a b : G) :
    (eR ⟨⁅a, b⁆, commutator_mem_exponentTwoLayer_top a b⟩).1.toAdd =
      ((2 * (binaryC4CommutatorForm hR eR e
        (e (QuotientGroup.mk' P₂ a)).toAdd (e (QuotientGroup.mk' P₂ b)).toAdd).val : ℕ) :
          ZMod 4) := by
  let q := QuotientGroup.mk' P₂
  let f := (MonoidHom.fst _ _).comp eR.toMonoidHom
  have hcomm : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ P₂ := le_sup_left
  have hq : (q b) ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (square_mem_exponentTwoLayer (mem_top b))
  have h := c4EvenBit_toAdd _ (centralQuotientCommutator_sq hR hcomm f (q a) (q b) hq)
  rw [show q a = QuotientGroup.mk' P₂ a from rfl,
    show q b = QuotientGroup.mk' P₂ b from rfl, centralQuotientCommutator_mk] at h
  unfold binaryC4CommutatorForm
  rw [binaryC4BilinForm_apply]
  simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, centralQuotientCommutator_mk]
  exact h

/-- Every chosen quotient basis lifts to generators whose squares use only the low
cyclic bit, and whose cyclic commutator coordinates are prescribed by the form. -/
theorem exists_generators_normalizing_c4 [Finite G] {d : ℕ} (hG : IsPGroup 2 G)
    (hR : P₂ ≤ center G) (eR : P₂ ≃* (Multiplicative (ZMod 4) × T))
    (e : (G ⧸ P₂) ≃* Multiplicative (Fin d → ZMod 2))
    (b : Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2)) :
    ∃ x : Fin d → G, closure (Set.range x) = ⊤ ∧
      (∀ i, e (QuotientGroup.mk' P₂ (x i)) = Multiplicative.ofAdd (b i)) ∧
      (∀ i, (eR ⟨x i ^ 2, square_mem_exponentTwoLayer (mem_top (x i))⟩).1.toAdd.val < 2) ∧
      ∀ i j, (eR ⟨⁅x i, x j⁆, commutator_mem_exponentTwoLayer_top (x i) (x j)⟩).1.toAdd =
        ((2 * (binaryC4CommutatorForm hR eR e (b i) (b j)).val : ℕ) : ZMod 4) := by
  have hlift (i : Fin d) : ∃ x : G,
      e (QuotientGroup.mk' P₂ x) = Multiplicative.ofAdd (b i) ∧
      (eR ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩).1.toAdd.val < 2 := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective P₂ (e.symm (Multiplicative.ofAdd (b i)))
    obtain ⟨y, hy, _, hlow⟩ := exists_quotient_lift_low_square hR eR x
      (square_mem_exponentTwoLayer (mem_top x))
    exact ⟨y, by rw [hy, hx, e.apply_symm_apply], hlow⟩
  choose x hx hlow using hlift
  refine ⟨x, closure_eq_top_of_lifts_binary_basis hG e b x hx, hx, hlow, ?_⟩
  intro i j
  simpa only [hx, toAdd_ofAdd] using binaryC4CommutatorForm_coord hR eR e (x i) (x j)

end Erdos1160

/-- info: 'Erdos1160.exists_generators_normalizing_c4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generators_normalizing_c4
