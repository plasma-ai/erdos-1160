module

public import Erdos1160.NormalPrime

import Erdos1160.CentralExtensionTransfer
import Erdos1160.Order660Count
import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.SylowCore

/-!
# The normal order-two count at order 1320

The quotient has order 660. Its Sylow two subgroup has order four and
odd index, so transfer determines the extension class from sixteen
binary factor-set values.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

private theorem order1320_binary_kernel_commutes {E Q : Type*} [Group E] [Group Q]
    (S : GroupExtension (CyclicPrime 2) E Q) (n : CyclicPrime 2) (x : E) :
    Commute (S.inl n) x := by
  let z : CyclicPrime 2 := Multiplicative.ofAdd 1
  have hcases : ∀ t : CyclicPrime 2, t = 1 ∨ t = z := by decide +kernel
  have hz : z ≠ 1 := by decide +kernel
  have h (e : MulAut (CyclicPrime 2)) (t : CyclicPrime 2) : e t = t := by
    rcases hcases t with rfl | rfl
    · exact map_one e
    · exact (hcases (e z)).resolve_left (fun h1 => hz (e.injective (h1.trans e.map_one.symm)))
  have he := S.inl_conjAct_comm (n := n) (e := x)
  rw [h] at he
  exact (mul_inv_eq_iff_eq_mul.mp he.symm).symm

private theorem order1320_fixed_quotient_binary_extensions_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 660) : gWith (ExtensionOfKernelOrder 2 Q) 1320 ≤ 65536 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 165)
    hQ (by decide)
  have hpow (n : CyclicPrime 2) : n ^ (P : Subgroup Q).index = n := by
    rw [hidx]
    exact (by decide +kernel : ∀ n : CyclicPrime 2, n ^ 165 = n) n
  have hc2 : Nat.card (CyclicPrime 2) = 2 := Nat.card_zmod 2
  let X := classesWith (ExtensionOfKernelOrder 2 Q) 1320
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nonempty (GroupExtension (CyclicPrime 2) E Q) ∧
      cls E = x.val := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, hE⟩ := x.property
    exact ⟨E, ⟨changeKernel (mulEquivOfPrimeCardEq hc2 hN) S⟩, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension (CyclicPrime 2) (E x) Q := (hrep x).choose_spec.1.some
  let code (x : X) (a b : P) : CyclicPrime 2 :=
    (S x).normalizedSection.factorSet (a : Q) (b : Q)
  have hinj : Function.Injective code := by
    intro x y hxy
    have hf (a b : Q) (ha : a ∈ P) (hb : b ∈ P) :
        (S x).normalizedSection.factorSet a b = (S y).normalizedSection.factorSet a b :=
      congrFun (congrFun hxy (⟨a, ha⟩ : P)) (⟨b, hb⟩ : P)
    have he := Section.mulEquiv_of_same_central_data_on_subgroup
      (S x).normalizedSection (S y).normalizedSection (S x).normalizedSection_one
      (S y).normalizedSection_one (order1320_binary_kernel_commutes (S x))
      (order1320_binary_kernel_commutes (S y)) (P : Subgroup Q) hpow hf
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  change Nat.card X ≤ 65536
  calc
    _ ≤ Nat.card (P → P → CyclicPrime 2) := Nat.card_le_card_of_injective code hinj
    _ = 65536 := by
      rw [Nat.card_fun, Nat.card_fun]
      change (Nat.card (CyclicPrime 2) ^ Nat.card (P : Subgroup Q)) ^ Nat.card (P : Subgroup Q) = 65536
      rw [hP, hc2]
      decide

/-- The order-1320 classes with a normal subgroup of order two fit the binary extension count. -/
theorem order1320_normal_two_classes_le : gWith (HasNormalPrime 2) 1320 ≤ 43253760 := by
  let A (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 660 ∧ True ∧
    ExtensionOfKernelOrder 2 Q E
  have hcover : classesWith (HasNormalPrime 2) 1320 ⊆ classesWith A 1320 := by
    rintro _ ⟨E, ⟨hE, N, hNnormal, hN⟩, hcls⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (E ⧸ N) = 660 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hE, hN]
    have hExt : ExtensionOfKernelOrder 2 (E ⧸ N) E :=
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl (E ⧸ N))
    exact ⟨E, ⟨hE, FiniteGrp.of (E ⧸ N), hQ, trivial, hExt⟩, hcls⟩
  calc
    _ ≤ gWith A 1320 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ gWith (fun _ => True) 660 * 65536 :=
      gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True) 2 660 65536
        (fun Q hQ _ => order1320_fixed_quotient_binary_extensions_le Q hQ)
    _ = g 660 * 65536 := by simp [gWith, g]
    _ ≤ 43253760 := Nat.mul_le_mul_right 65536 order660_le

end Erdos1160

/-- info: 'Erdos1160.order1320_normal_two_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1320_normal_two_classes_le
