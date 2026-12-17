module

public import Erdos1160.OrderThreeHundredTwentyFourActions
public import Erdos1160.RelativeSylowHomCount

import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.Order144NormalNine
import all Erdos1160.OrderNineAlternatingAction
import Erdos1160.OrderOneHundredFortySeven
import all Erdos1160.OrderTwoHundredSixteenNormal
import Erdos1160.PrimeMatrixActionCount
import Erdos1160.SylowCore

/-!
# Alternating action representatives for ternary kernels

First restrict to the normal Klein four subgroup. Its stabilizer under
conjugation normalizes the action of the order-three complement.
-/

@[expose] public section

namespace Erdos1160

/-- Sylow bounds give a representative count for actions of the alternating
group on four points. -/
theorem exists_order972_alternating_action_cover {A : Type} [Group A] [Finite A]
    [Fact (Nat.Prime 2)] [Fact (Nat.Prime 3)]
    (S : Sylow 2 A) {B₂ B₃ : ℕ} (h₂ : Nat.card {s : S // s ^ 2 = 1} ≤ B₂) (h₂pos : 0 < B₂)
    (h₃ : ∀ T : Sylow 3 A, Nat.card T ≤ B₃) (h₃pos : 0 < B₃) :
    ∃ C : Set (alternatingGroup (Fin 4) →* A), Nat.card C ≤ B₂ ^ 2 * B₃ ∧
      ∀ φ : alternatingGroup (Fin 4) →* A,
        ∃ e : A, (MulAut.conj e).toMonoidHom.comp φ ∈ C := by
  let Q := alternatingGroup (Fin 4)
  let R : Subgroup Q := alternatingGroup.kleinFour (Fin 4)
  let P : Sylow 3 Q := default
  let : R.Normal := alternatingGroup.normal_kleinFour (by simp)
  have hQ : Nat.card Q = 12 := alternatingGroup.card_of_card_eq_four (by simp)
  have hR : Nat.card R = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hP : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 4) hQ (by decide)).1
  have hgen : R ⊔ P.toSubgroup = ⊤ :=
    (Subgroup.isComplement'_of_coprime (by rw [hR, hP, hQ])
      (by rw [hR, hP]; decide)).sup_eq_top
  obtain ⟨C, hC, hcover⟩ := exists_two_normal_relative_action_cover_of_hom_count R P.toSubgroup
    (IsPGroup.of_card (n := 2) hR) P.isPGroup' hgen S h₃
  have hRrank := rank_le_two_of_card_prime_sq Nat.prime_two hR
  have hPrank := rank_le_of_card_prime_pow P Nat.prime_three (a := 1) hP
  have hRhom : Nat.card (R →* S) ≤ B₂ ^ 2 :=
    (card_square_one_action_hom_le (fun r : R => kleinFour_sq r)).trans
      ((Nat.pow_le_pow_left h₂ _).trans (Nat.pow_le_pow_right h₂pos hRrank))
  refine ⟨C, hC.trans ?_, hcover⟩
  calc
    _ ≤ B₂ ^ 2 * B₃ ^ 1 := Nat.mul_le_mul
      hRhom (Nat.pow_le_pow_right h₃pos hPrank)
    _ = _ := by rw [pow_one]

/-- The split alternating quotients used at order 972 have at most
3,888 isomorphism classes. -/
theorem gWith_order324_elementary_alternating_split_le :
    gWith (HasSplitPresentation (FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3)))
      (FiniteGrp.of (alternatingGroup (Fin 4)))) 324 ≤ 3888 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3))
  let Q := FiniteGrp.of (alternatingGroup (Fin 4))
  have hN : Nat.card N = 27 := by
    change Nat.card (Fin 3 → ZMod 3) = 27
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rfl
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (alternatingGroup (Fin 4) →* MulAut N) := Finite.of_injective
    (fun φ : alternatingGroup (Fin 4) →* MulAut N => (φ : alternatingGroup (Fin 4) → MulAut N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hS := (sylow_action_bounds_order_twenty_seven hN S).1.2
  have hT (T : Sylow 3 (MulAut N)) : Nat.card T ≤ 27 :=
    (card_sylow_mulAut_prime_coordinates T).trans_le (by decide)
  obtain ⟨C, hC, hcover⟩ := exists_order972_alternating_action_cover S hS
    (by decide) hT (by decide)
  apply gWith_split_le_of_representatives N Q 324 3888
  let : Finite C := Finite.of_injective (fun φ : C => φ.val) Subtype.val_injective
  refine ⟨C, inferInstance, Subtype.val, hC, ?_⟩
  intro φ
  obtain ⟨e, he⟩ := hcover φ
  exact ⟨⟨_, he⟩, ⟨SemidirectProduct.congr' e (MulEquiv.refl Q)⟩⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_order324_elementary_alternating_split_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order324_elementary_alternating_split_le
