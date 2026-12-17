module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.CoprimeExtensionCount
public import Erdos1160.RestrictedQuotientExtensionCount
public import Erdos1160.TrivialExtension
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Extensions over Sylow-seven images of order 336

A kernel of order two contributes at most 64 classes. A kernel of order
six can first be quotiented by its characteristic subgroup of order three.
-/

@[expose] public section

namespace Erdos1160

open Subgroup

private abbrev Two := Multiplicative (ZMod 2)

private theorem card_two : Nat.card Two = 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem extensionOfKernelOrder_two_iff {Q : Type} [Group Q] (E : FiniteGrp.{0}) :
    ExtensionOfKernelOrder 2 Q E ↔ Nonempty (GroupExtension Two E Q) := by
  constructor
  · rintro ⟨N, hN, ⟨S⟩⟩
    exact ⟨changeKernel (mulEquivOfPrimeCardEq hN card_two).symm S⟩
  · rintro ⟨S⟩
    exact ⟨FiniteGrp.of Two, card_two, ⟨S⟩⟩

/-- Kernel-two extensions contribute at most 64 classes when the Sylow two
subgroup of the quotient has order eight. -/
theorem gWith_extensionOfKernelOrder_two_le_sixty_four {Q : Type} [Group Q] [Finite Q]
    {m : ℕ} (hm : Odd m) (hQ : Nat.card Q = 8 * m) :
    gWith (ExtensionOfKernelOrder 2 Q) (2 * Nat.card Q) ≤ 64 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := Classical.choice inferInstance
  obtain ⟨hP, hPidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 3) (k := m) hQ hm.not_two_dvd_nat
  let : IsCyclic Two := isCyclic_of_prime_card card_two
  have ha : Nat.card (MulAut Two) = 1 := by rw [IsCyclic.card_mulAut, card_two]; decide
  let : Subsingleton (MulAut Two) := Finite.card_le_one_iff_subsingleton.mp ha.le
  have huniv : Nat.card (Set.univ : Set (Q →* MulAut Two)) = 1 := by
    let : Nonempty (Set.univ : Set (Q →* MulAut Two)) := ⟨⟨1, Set.mem_univ _⟩⟩
    let : Subsingleton (Q →* MulAut Two) := ⟨fun f g => DFunLike.ext _ _ fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  have hcop : (Nat.card Two).Coprime (P : Subgroup Q).index := by
    rw [card_two, hPidx]
    exact Nat.coprime_two_left.mpr hm
  have hbound := gWith_abelian_extension_le_of_action_cover Two Q (P : Subgroup Q) hP hcop
    Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
  have hpred : ExtensionOfKernelOrder 2 Q = fun (E : FiniteGrp.{0}) => Nonempty (GroupExtension Two E Q) := by
    funext E
    exact propext (extensionOfKernelOrder_two_iff E)
  rw [hpred]
  simpa only [card_two, huniv, one_mul, show (2 : ℕ) ^ (3 + 1).choose 2 = 64 by decide] using hbound

/-- A kernel of order six contains a characteristic subgroup of order three.
Quotienting by it leaves an extension of the original quotient by a group
of order two. -/
theorem extensionOfKernelOrder_six_factors {Q : Type} [Group Q] [Finite Q]
    {E : FiniteGrp.{0}} (hQ : Nat.card Q = 56) (hE : Nat.card E = 336)
    (h : ExtensionOfKernelOrder 6 Q E) :
    ∃ F : FiniteGrp.{0}, Nat.card F = 112 ∧ ExtensionOfKernelOrder 2 Q F ∧
      ExtensionOfKernelOrder 3 F E := by
  obtain ⟨N, hN, ⟨S⟩⟩ := h
  let K := S.rightHom.ker
  have hK : Nat.card K = 6 := by
    change Nat.card S.rightHom.ker = 6
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (Equiv.ofInjective S.inl S.inl_injective)).symm.trans hN
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 K := Classical.choice inferInstance
  obtain ⟨hP, hPidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 2) hK (by decide)
  have hd : Nat.card (Sylow 3 K) ∣ 2 := hPidx ▸ P.card_dvd_index
  have hmod := card_sylow_modEq_one 3 K
  change Nat.card (Sylow 3 K) % 3 = 1 at hmod
  have hone : Nat.card (Sylow 3 K) = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let : (P : Subgroup K).Characteristic := P.characteristic_of_subsingleton
  let L := (P : Subgroup K).map K.subtype
  let : L.Normal := inferInstance
  have hLK : L ≤ K := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  have hL : Nat.card L = 3 := by
    simpa only [pow_one] using
      (Subgroup.card_subtype K (P : Subgroup K)).trans hP
  let F := FiniteGrp.of (E ⧸ L)
  have hF : Nat.card F = 112 := by
    change Nat.card (E ⧸ L) = 112
    have h := L.card_mul_index
    rw [L.index_eq_card, hL, hE] at h
    omega
  let M := K.map (QuotientGroup.mk' L)
  let : M.Normal := (inferInstance : K.Normal).map _ (QuotientGroup.mk'_surjective L)
  let e : (E ⧸ L) ⧸ M ≃* Q := (QuotientGroup.quotientQuotientEquivQuotient L K hLK).trans
    (QuotientGroup.quotientKerEquivOfSurjective S.rightHom S.rightHom_surjective)
  have hM : Nat.card M = 2 := by
    have h := M.card_mul_index
    have hi := M.index_eq_card.trans ((Nat.card_congr e.toEquiv).trans hQ)
    rw [hi, show Nat.card (E ⧸ L) = 112 from hF] at h
    omega
  have ht := @extensionOfKernelOrder_of_quotient F Q _ M (show M.Normal from inferInstance) e
  have hthree := extensionOfKernelOrder_of_quotient (E := E) L (MulEquiv.refl (E ⧸ L))
  exact ⟨F, hF, hM ▸ ht, hL ▸ hthree⟩

/-- At most eight actions contribute order-336 extensions with kernel three
and a quotient generated by at most three elements. -/
theorem gWith_order336_kernel_three_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 112)
    (hr : Group.rank Q ≤ 3) : gWith (ExtensionOfKernelOrder 3 Q) 336 ≤ 8 := by
  have hcop : Nat.Coprime 3 (Nat.card Q) := by rw [hQ]; decide
  exact (gWith_coprime_prime_extension_le Q 3 336 Nat.prime_three hcop).trans
    (Nat.pow_le_pow_right (by decide) hr)

private theorem coprime_restriction_injective {Q A : Type*} [Group Q] [Finite Q]
    [CommGroup A] [Finite A] (P : Subgroup Q) (hcop : P.index.Coprime (Nat.card A)) :
    Function.Injective (fun f : Q →* A => f.comp P.subtype) := by
  intro f g h
  let d : Q →* A := f * g⁻¹
  have hle : P ≤ d.ker := by
    intro x hx
    have hfg : f x = g x := DFunLike.congr_fun h (⟨x, hx⟩ : P)
    change f x * (g x)⁻¹ = 1
    rw [hfg, mul_inv_cancel]
  have hidx : d.ker.index = 1 := Nat.eq_one_of_dvd_coprimes hcop
    (index_dvd_of_le hle) (index_ker d ▸ card_subgroup_dvd_card d.range)
  have hker : d.ker = ⊤ := index_eq_one.mp hidx
  apply MonoidHom.ext
  intro x
  have hx : x ∈ d.ker := hker ▸ mem_top x
  change f x * (g x)⁻¹ = 1 at hx
  exact mul_inv_eq_one.mp hx

/-- An order-112 quotient contributes at most sixteen actions on a
kernel of order three, regardless of the generator rank of the quotient. -/
theorem gWith_order336_kernel_three_le_sixteen (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 112) :
    gWith (ExtensionOfKernelOrder 3 Q) 336 ≤ 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := FiniteGrp.of (CyclicPrime 3)
  have hN : Nat.card N = 3 := by
    change Nat.card (Multiplicative (ZMod 3)) = 3
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic N := isCyclic_of_prime_card hN
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) = 2 := by
    rw [IsCyclic.card_mulAut, hN]
    decide
  let : IsCyclic (MulAut N) := isCyclic_of_prime_card hAut
  let : CommGroup (MulAut N) := IsCyclic.commGroup
  let P : Sylow 2 Q := Classical.choice inferInstance
  obtain ⟨hP, hPidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 7)
    hQ (by decide)
  have hcopP : (P : Subgroup Q).index.Coprime (Nat.card (MulAut N)) := by
    rw [hPidx, hAut]
    decide
  let : Finite (P →* MulAut N) := Finite.of_injective
    (fun f : P →* MulAut N => (f : P → MulAut N)) DFunLike.coe_injective
  have hHom : Nat.card (Q →* MulAut N) ≤ 16 := by
    calc
      _ ≤ Nat.card (P →* MulAut N) :=
        Nat.card_le_card_of_injective _ (coprime_restriction_injective _ hcopP)
      _ ≤ Nat.card (MulAut N) ^ Group.rank P := Erdos1160.card_monoidHom_le_card_pow_rank
      _ ≤ 2 ^ 4 := by
        rw [hAut]
        exact Nat.pow_le_pow_right (by decide) (rank_le_of_card_two_pow P hP)
  have hcop : (Nat.card N).Coprime (Nat.card Q) := by rw [hN, hQ]; decide
  have hpred : ExtensionOfKernelOrder 3 Q = fun (E : FiniteGrp.{0}) =>
      Nonempty (GroupExtension N E Q) := by
    funext E
    apply propext
    constructor
    · rintro ⟨K, hK, ⟨S⟩⟩
      exact ⟨changeKernel (mulEquivOfPrimeCardEq hN hK) S⟩
    · rintro ⟨S⟩
      exact ⟨N, hN, ⟨S⟩⟩
  rw [hpred]
  exact (gWith_coprime_extension_le N Q 336 hcop).trans hHom

/-- Quotienting by the characteristic trio of a kernel of order six reduces
the order-336 count to kernel-two classes and coprime actions. -/
theorem gWith_order336_kernel_six_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 56) : gWith (ExtensionOfKernelOrder 6 Q) 336 ≤ 1024 := by
  let A (F : FiniteGrp.{0}) := ExtensionOfKernelOrder 2 Q F
  let R (E : FiniteGrp.{0}) := ∃ F : FiniteGrp.{0}, Nat.card F = 112 ∧ A F ∧
    ExtensionOfKernelOrder 3 F E
  have hsub : classesWith (ExtensionOfKernelOrder 6 Q) 336 ⊆ classesWith R 336 := by
    rintro _ ⟨E, ⟨hE, h⟩, rfl⟩
    exact ⟨E, ⟨hE, extensionOfKernelOrder_six_factors hQ hE h⟩, rfl⟩
  have hA : gWith A 112 ≤ 64 := by
    have hQ' : Nat.card Q = 8 * 7 := hQ
    simpa only [hQ] using
      (gWith_extensionOfKernelOrder_two_le_sixty_four (by decide : Odd 7) hQ')
  have hB (F : FiniteGrp.{0}) (hF : Nat.card F = 112) (_ : A F) :
      gWith (ExtensionOfKernelOrder 3 F) (3 * 112) ≤ 16 :=
    gWith_order336_kernel_three_le_sixteen F hF
  exact ((Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le A 3 112 16 hB)).trans
      (Nat.mul_le_mul_right _ hA)

end Erdos1160

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_two_le_sixty_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_two_le_sixty_four

/-- info: 'Erdos1160.gWith_order336_kernel_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order336_kernel_three_le

/-- info: 'Erdos1160.gWith_order336_kernel_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order336_kernel_six_le

/-- info: 'Erdos1160.gWith_order336_kernel_three_le_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order336_kernel_three_le_sixteen
