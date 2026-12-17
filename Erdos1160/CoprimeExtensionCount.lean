module

public import Erdos1160.NormalPrime
public import Erdos1160.SplitActionCount

/-!
# Counting extensions with coprime kernel and quotient

Schur-Zassenhaus supplies a complement, so homomorphisms into the kernel
automorphisms suffice to count the classes.
-/

@[expose] public section

namespace Erdos1160

/-- An extension with coprime kernel and quotient is a semidirect product. -/
theorem GroupExtension.exists_mulEquiv_semidirectProduct_of_coprime
    {N E Q : Type*} [Group N] [Group E] [Group Q] [Finite E]
    (S : GroupExtension N E Q) (hcop : (Nat.card N).Coprime (Nat.card Q)) :
    ∃ φ : Q →* MulAut N, Nonempty (E ≃* N ⋊[φ] Q) := by
  let A := S.rightHom.ker
  let eN : N ≃* A := (MonoidHom.ofInjective S.inl_injective).trans
    (MulEquiv.subgroupCongr S.range_inl_eq_ker_rightHom)
  let eQ : E ⧸ A ≃* Q := S.quotientKerRightHomEquivRight
  have hcopA : (Nat.card A).Coprime A.index := by
    rwa [← Nat.card_congr eN.toEquiv, A.index_eq_card, Nat.card_congr eQ.toEquiv]
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcopA
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hH).symm.trans
    (SemidirectProduct.congr' eN.symm (hH.symm.QuotientMulEquiv.symm.trans eQ))⟩⟩

/-- A coprime extension over a fixed kernel and quotient is counted by at most
one class per action on the kernel. -/
theorem gWith_coprime_extension_le (N Q : FiniteGrp.{0}) (n : ℕ)
    (hcop : (Nat.card N).Coprime (Nat.card Q)) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) n ≤ Nat.card (Q →* MulAut N) := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (Q →* MulAut N) := Finite.of_injective
    (fun f : Q →* MulAut N => (f : Q → MulAut N)) DFunLike.coe_injective
  refine (Set.ncard_le_ncard ?_ (classesWith_finite (HasSplitPresentation N Q) n)).trans ?_
  · rintro _ ⟨E, ⟨hE, ⟨S⟩⟩, rfl⟩
    exact ⟨E, ⟨hE, GroupExtension.exists_mulEquiv_semidirectProduct_of_coprime S hcop⟩, rfl⟩
  · exact gWith_split_le_of_representatives N Q n _
      ⟨Q →* MulAut N, inferInstance, id, le_rfl, fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩

/-- A prime-order kernel in a coprime extension gives an action bound that
uses only the generating rank of the quotient. -/
theorem gWith_coprime_prime_extension_le (Q : FiniteGrp.{0}) (p n : ℕ)
    (hp : p.Prime) (hcop : p.Coprime (Nat.card Q)) :
    gWith (ExtensionOfKernelOrder p Q) n ≤ (p - 1) ^ Group.rank Q := by
  let : Fact p.Prime := ⟨hp⟩
  let N := FiniteGrp.of (CyclicPrime p)
  have hN : Nat.card N = p := by
    change Nat.card (Multiplicative (ZMod p)) = p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic N := isCyclic_of_prime_card hN
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) = p - 1 := by
    rw [IsCyclic.card_mulAut, hN, Nat.totient_prime hp]
  have hsub : classesWith (ExtensionOfKernelOrder p Q) n ⊆
      classesWith (fun E => Nonempty (GroupExtension N E Q)) n := by
    rintro _ ⟨E, ⟨hE, K, hK, ⟨S⟩⟩, rfl⟩
    exact ⟨E, ⟨hE, ⟨changeKernel (mulEquivOfPrimeCardEq hN hK) S⟩⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
    ((gWith_coprime_extension_le N Q n (hN.symm ▸ hcop)).trans
      (hAut ▸ card_monoidHom_le_card_pow_rank))

end Erdos1160

/-- info: 'Erdos1160.gWith_coprime_prime_extension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_coprime_prime_extension_le
