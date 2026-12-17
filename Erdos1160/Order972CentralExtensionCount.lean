module

public import Erdos1160.Order972ElementaryActions
public import Erdos1160.RestrictedQuotientExtensionCount

import Erdos1160.AbelianExtensionSylowCount
import all Erdos1160.OrderSeventyTwoLift
import Erdos1160.SylowCore

/-!
# Extensions by a central cyclic group of order three
-/

@[expose] public section

namespace Erdos1160

private abbrev TernaryThree := Multiplicative (Fin 3 → ZMod 3)
private abbrev Three := Multiplicative (ZMod 3)
private abbrev AlternatingFour := alternatingGroup (Fin 4)

private theorem order324_alternating_split_action_eq_one
    (Q : FiniteGrp.{0})
    (hQ : HasSplitPresentation (FiniteGrp.of TernaryThree) (FiniteGrp.of AlternatingFour) Q)
    (α : Q →* MulAut Three) : α = 1 := by
  let : Finite (MulAut Three) := Finite.of_injective
    (fun a : MulAut Three => (a : Three → Three)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut Three) = 2 := by
    rw [IsCyclic.card_mulAut]
    change Nat.totient (Nat.card (ZMod 3)) = 2
    rw [Nat.card_zmod]
    decide
  obtain ⟨φ, ⟨e⟩⟩ := hQ
  let ψ := α.comp e.symm.toMonoidHom
  have hleft (v : TernaryThree) : ψ (SemidirectProduct.inl v) = 1 := by
    let u : TernaryThree →* MulAut Three := ψ.comp SemidirectProduct.inl
    have h₃ := (orderOf_map_dvd u v).trans (orderOf_dvd_natCard v)
    have hE : Nat.card TernaryThree = 27 := by
      change Nat.card (Fin 3 → ZMod 3) = 27
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      rfl
    rw [hE] at h₃
    have h₂ := orderOf_dvd_natCard (u v)
    rw [hAut] at h₂
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h₂ h₃))
  have hright := alternating_hom_eq_one_of_card_two hAut (ψ.comp SemidirectProduct.inr)
  apply MonoidHom.ext
  intro x
  let y := e x
  have hy : ψ y = 1 := calc
    ψ y = ψ (SemidirectProduct.inl y.left) * ψ (SemidirectProduct.inr y.right) := by
      rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right]
    _ = 1 := (congrArg₂ (· * ·) (hleft y.left)
      (show ψ (SemidirectProduct.inr y.right) = 1 from DFunLike.congr_fun hright y.right)).trans (mul_one 1)
  change α x = 1
  simpa only [ψ, y, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hy

private theorem gWith_order972_fixed_split_quotient_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 324)
    (hA : HasSplitPresentation (FiniteGrp.of TernaryThree) (FiniteGrp.of AlternatingFour) Q) :
    gWith (ExtensionOfKernelOrder 3 Q) 972 ≤ 59049 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hN : Nat.card Three = 3 := Nat.card_zmod 3
  have hpred : ExtensionOfKernelOrder 3 Q = (fun G : FiniteGrp.{0} => Nonempty (GroupExtension Three G Q)) := by
    funext G
    apply propext
    constructor
    · rintro ⟨N, hN', ⟨S⟩⟩
      exact ⟨changeKernel (mulEquivOfPrimeCardEq hN hN') S⟩
    · intro h
      exact ⟨FiniteGrp.of Three, hN, h⟩
  let P : Sylow 3 Q := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 4) (k := 4) hQ (by decide)
  have hcop : (Nat.card Three).Coprime P.index := by rw [hN, hPi]; decide
  let A : Set (Q →* MulAut Three) := {1}
  have hcover (G : FiniteGrp.{0}) (S : GroupExtension Three G Q) :
      ∃ e : MulAut Three, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A := by
    refine ⟨1, Set.mem_singleton_iff.mpr ?_⟩
    rw [order324_alternating_split_action_eq_one Q hA S.quotientAction]
    ext x
    simp
  have h := gWith_abelian_extension_le_of_action_cover Three Q P.toSubgroup hP hcop A hcover
  rw [hN, hQ, show Nat.card A = 1 by rw [Nat.card_coe_set_eq, Set.ncard_singleton], one_mul] at h
  rw [hpred]
  exact h

/-- The order-972 extensions over the split alternating quotients of order
324 contribute at most 229,582,512 classes. -/
theorem gWith_order972_central_split_quotient_le :
    gWith (fun G => ∃ Q : FiniteGrp.{0}, Nat.card Q = 324 ∧
      HasSplitPresentation (FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3)))
        (FiniteGrp.of (alternatingGroup (Fin 4))) Q ∧ ExtensionOfKernelOrder 3 Q G)
      972 ≤ 229582512 := by
  exact (gWith_extensionOfKernelOrder_by_restricted_quotient_le _ 3 324 59049
    gWith_order972_fixed_split_quotient_le).trans
      (Nat.mul_le_mul_right _ gWith_order324_elementary_alternating_split_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order972_central_split_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order972_central_split_quotient_le
