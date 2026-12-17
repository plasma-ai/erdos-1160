module

public import Erdos1160.OrderTwentySevenModels
public import Erdos1160.OrderTwoActions
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Order fifty-four groups with a nonabelian Sylow three subgroup

For each nonabelian kernel, the conjugacy representatives of its involutions
give a finite family of order-two actions.
-/

@[expose] public section

namespace Erdos1160

/-- The pairs of generator images needed for the two nonabelian kernels. -/
abbrev OrderFiftyFourNonabelianKey := ↥orderTwentySevenInvolutionKeys

private noncomputable def nonabelianKernelAction (k : OrderFiftyFourNonabelianKey) :
    Multiplicative (ZMod 2) →* MulAut (orderTwentySevenModel k.val.1) := by
  classical
  exact if h : ∃ φ : Multiplicative (ZMod 2) →* MulAut (orderTwentySevenModel k.val.1),
      orderTwentySevenInvolutionImages k.val.1 (φ orderTwoGenerator) = k.val.2 then h.choose
    else 1

/-- The semidirect product associated with a pair of generator images. -/
@[no_expose] noncomputable def orderFiftyFourNonabelianKernelModel (k : OrderFiftyFourNonabelianKey) :
    FiniteGrp.{0} := by
  let A := orderTwentySevenModel k.val.1
  let φ := nonabelianKernelAction k
  let : Finite (A ⋊[φ] Multiplicative (ZMod 2)) :=
    Finite.of_equiv (A × Multiplicative (ZMod 2)) SemidirectProduct.equivProd.symm
  exact FiniteGrp.of (A ⋊[φ] Multiplicative (ZMod 2))

/-- Every action on a nonabelian kernel is represented by a normalized pair of images. -/
theorem exists_mulEquiv_orderFiftyFourNonabelianKernelModel (A : FiniteGrp.{0})
    (hA : Nat.card A = 27) (hcomm : ¬ IsAbelian A)
    (φ : Multiplicative (ZMod 2) →* MulAut A) :
    ∃ i, Nonempty ((A ⋊[φ] Multiplicative (ZMod 2)) ≃* orderFiftyFourNonabelianKernelModel i) := by
  obtain ⟨a, ⟨f⟩⟩ := exists_orderTwentySevenModel_iso A hA hcomm
  let ψ := (MulAut.congr f).toMonoidHom.comp φ
  let e := orderTwoSemidirectCongr φ ψ f (fun x => by simp [ψ, MulAut.congr])
  let α := ψ orderTwoGenerator
  have hα : Function.Involutive α := orderTwoAction_involutive ψ
  obtain ⟨u, β, hu, hk⟩ := exists_orderTwentySevenInvolutionImages_mem a α hα
  have hβ : Function.Involutive β := by
    intro x
    obtain ⟨y, rfl⟩ := u.surjective x
    rw [← hu y, ← hu (α y), hα]
  let k : OrderFiftyFourNonabelianKey := ⟨(a, orderTwentySevenInvolutionImages a β), hk⟩
  have hExists : ∃ θ : Multiplicative (ZMod 2) →* MulAut (orderTwentySevenModel a),
      orderTwentySevenInvolutionImages a (θ orderTwoGenerator) = k.val.2 := by
    exact ⟨orderTwoActionOfInvolutive β hβ, by rw [orderTwoActionOfInvolutive_generator]⟩
  have hrep : nonabelianKernelAction k orderTwoGenerator = β := by
    apply orderTwentySevenInvolutionImages_injective a
    classical
    change orderTwentySevenInvolutionImages a
      ((if h : ∃ θ : Multiplicative (ZMod 2) →* MulAut (orderTwentySevenModel a),
          orderTwentySevenInvolutionImages a (θ orderTwoGenerator) = k.val.2
        then h.choose else 1) orderTwoGenerator) = orderTwentySevenInvolutionImages a β
    rw [dite_eq_left hExists]
    exact hExists.choose_spec
  refine ⟨k, ⟨e.trans (orderTwoSemidirectCongr ψ (nonabelianKernelAction k) u ?_)⟩⟩
  intro x
  rw [hrep]
  exact hu x

/-- The nonabelian kernel models number at most twenty. -/
theorem card_orderFiftyFourNonabelianKey_le : Nat.card OrderFiftyFourNonabelianKey ≤ 20 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact orderTwentySevenInvolutionKeys_card_le

end Erdos1160
