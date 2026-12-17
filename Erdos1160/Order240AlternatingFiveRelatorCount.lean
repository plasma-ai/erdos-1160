module

public import Erdos1160.AlternatingFiveCentralExtension
import all Erdos1160.AlternatingFiveCentralExtension
import Erdos1160.AbelianExtensionTransfer
import Erdos1160.PrimeExtensionRelatorCode
import Erdos1160.PrimeCentralGeneratorTuple

/-!
# Three local relators for the order-four kernel over A5
-/

@[expose] public section

open CategoryTheory Equiv GroupExtension

namespace Erdos1160

open PrimePresentation

private theorem conjAct_eq_one_of_central {N E Q : Type} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (hc : ∀ n e, Commute (S.inl n) e) (e : E) :
    S.conjAct e = 1 := by
  ext n
  apply S.inl_injective
  rw [S.inl_conjAct_comm, MulAut.one_apply, ← (hc n e).eq, mul_assoc, mul_inv_cancel, mul_one]

private theorem fixed_kernel_four_restriction_le (N : Type) [CommGroup N] [Finite N]
    (hN : Nat.card N = 4) :
    gWith (fun E => Nonempty (GroupExtension N E A5)) 240 ≤ 64 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK : Nat.card klein = 2 ^ 2 := (Nat.card_congr
    (Equiv.ofInjective kleinElem kleinElem_injective).symm).trans (Nat.card_fin 4)
  obtain ⟨t⟩ := exists_triangularTuple hK
  obtain ⟨c⟩ := exists_primeRelatorWords (by decide : 0 < 2) t
  let X := classesWith (fun E => Nonempty (GroupExtension N E A5)) 240
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nonempty (GroupExtension N E A5) ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hE⟩, hcls⟩ := x.property
    exact ⟨E, hE, hcls⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) := (hrep x).choose_spec.1.some
  let l (x : X) (i : Fin 2) := ((S x).restrict klein).surjInvRightHom (t.generator i)
  have hl (x : X) (i : Fin 2) : ((S x).restrict klein).rightHom (l x i) = t.generator i :=
    ((S x).restrict klein).surjInvRightHom.rightHom_section _
  have hcent (x : X) := central_inl_of_card_four hN (S x)
  have haction (x : X) : (S x).quotientAction = 1 := by
    ext z
    exact DFunLike.congr_fun (conjAct_eq_one_of_central (S x) (hcent x) ((S x).normalizedSection z)) _
  have hres (x : X) (i : Fin 2) : ((S x).restrict klein).conjAct (l x i) = 1 :=
    conjAct_eq_one_of_central _ (fun n e => Subtype.ext (hcent x n e.val).eq) _
  let code (x : X) := extensionRelatorCode c ((S x).restrict klein) (l x)
  have hinj : Function.Injective code := by
    intro x y hcode
    obtain ⟨e⟩ := extension_equiv_of_eq_relatorCode (by decide) hK c
      ((S x).restrict klein) ((S y).restrict klein) (l x) (l y) (hl x) (hl y)
      (fun i => (hres x i).trans (hres y i).symm) hcode
    obtain ⟨e'⟩ := equiv_of_equiv_restrict ((haction x).trans (haction y).symm) klein
      (by rw [hN, klein_index]; decide) e
    exact Subtype.ext ((hrep x).choose_spec.2.symm.trans
      (((cls_eq_iff _ _).2 ⟨e'.toMulEquiv⟩).trans (hrep y).choose_spec.2))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (ExtensionRelatorCode N 2) := Nat.card_le_card_of_injective code hinj
    _ = 64 := by rw [card_extensionRelatorCode, hN]; decide

/-- There are at most 128 classes of order 240 with an order-four kernel and quotient A5. -/
theorem gWith_alternatingFive_extensionOfKernelOrder_four_le_128 :
    gWith (ExtensionOfKernelOrder 4 (alternatingGroup (Fin 5))) 240 ≤ 128 := by
  rw [show 128 = g 4 * 64 by rw [g_four]]
  refine gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E A5)) 4 240 64 ?_ ?_
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm.is_comm.comm }
    exact fixed_kernel_four_restriction_le N hN

end Erdos1160

/--
info: 'Erdos1160.gWith_alternatingFive_extensionOfKernelOrder_four_le_128' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternatingFive_extensionOfKernelOrder_four_le_128
