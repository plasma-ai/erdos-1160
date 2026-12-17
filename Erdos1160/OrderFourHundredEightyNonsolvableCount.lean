module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.OrderFourHundredEightyNonsolvableCenter
import Erdos1160.FifteenExtensionReduction
import Erdos1160.OrderFourAndSix
import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.SymmetricFiveCentralExtension
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Nonsolvable groups of order 480 with a normal subgroup of order two

An extension by a kernel of order two is determined by its restriction to
a Sylow two subgroup of the quotient. Only nonsolvable quotient classes
of order 240 contribute.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory

private abbrev Order480CyclicTwo := Multiplicative (ZMod 2)

private theorem gWith_order_four_hundred_eighty_fixed_two_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 240) : gWith (ExtensionOfKernelOrder 2 Q) 480 ≤ 1024 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC2 : Nat.card Order480CyclicTwo = 2 := Nat.card_zmod 2
  have hAut : Nat.card (MulAut Order480CyclicTwo) = 1 := by
    rw [IsCyclic.card_mulAut, hC2]
    decide
  have : Subsingleton (MulAut Order480CyclicTwo) := (Nat.card_eq_one_iff_unique.mp hAut).1
  let P : Sylow 2 Q := default
  have hP : Nat.card P = 2 ^ 4 := (sylow_card_index_of_card_eq_prime_pow_mul P hQ
    (by decide : ¬ 2 ∣ 15)).1
  have hcop : (Nat.card Order480CyclicTwo).Coprime P.index := by
    rw [hC2]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index
  let A : Set (Q →* MulAut Order480CyclicTwo) := {1}
  have hcover (E : FiniteGrp.{0}) (S : GroupExtension Order480CyclicTwo E Q) :
      ∃ e : MulAut Order480CyclicTwo, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A := by
    refine ⟨1, Set.mem_singleton_iff.mpr ?_⟩
    apply MonoidHom.ext
    intro q
    exact Subsingleton.elim _ _
  have h := gWith_abelian_extension_le_of_action_cover Order480CyclicTwo Q P.toSubgroup hP hcop A hcover
  have hA : Nat.card A = 1 := by simp [A]
  rw [hQ, hC2, hA] at h
  change gWith (fun E => Nonempty (GroupExtension Order480CyclicTwo E Q)) 480 ≤ 1024 at h
  apply (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans h
  rintro _ ⟨E, ⟨hE, N, hN, ⟨S⟩⟩, rfl⟩
  exact ⟨E, ⟨hE, ⟨changeKernel (mulEquivOfPrimeCardEq hC2 hN) S⟩⟩, rfl⟩

private theorem gWith_alternating_five_kernel_four_le :
    gWith (ExtensionOfKernelOrder 4 (alternatingGroup (Fin 5))) 240 ≤ 128 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := alternatingGroup (Fin 5)
  have hQ : Nat.card Q = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hg4 : g 4 = 2 := g_four
  rw [show 128 = g 4 * 64 by rw [hg4]]
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    have hc := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := hc.is_comm.comm }
    let : Finite (MulAut N) :=
      Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    have hAut : Nat.card (MulAut N) ≤ 24 := calc
      _ ≤ Nat.card (Equiv.Perm N) := Nat.card_le_card_of_injective MulEquiv.toEquiv
        (fun _ _ h => MulEquiv.ext fun z => congrArg (fun e : Equiv.Perm N => e z) h)
      _ = 24 := by rw [Nat.card_perm, hN]; decide
    let P : Sylow 2 Q := default
    have hP : Nat.card P = 2 ^ 2 := (sylow_card_index_of_card_eq_prime_pow_mul P hQ
      (by decide : ¬ 2 ∣ 15)).1
    have hcop : (Nat.card N).Coprime P.index := by
      rw [hN, show 4 = 2 ^ 2 by decide]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left _
    let A : Set (Q →* MulAut N) := {1}
    have hcover (E : FiniteGrp.{0}) (S : GroupExtension N E Q) :
        ∃ e : MulAut N, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A := by
      have hker : S.quotientAction.ker = ⊤ := by
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal S.quotientAction.ker with h | h
        · have hle := Nat.card_le_card_of_injective S.quotientAction
            ((MonoidHom.ker_eq_bot_iff _).mp h)
          omega
        · exact h
      refine ⟨1, Set.mem_singleton_iff.mpr ?_⟩
      apply MonoidHom.ext
      intro q
      have hq : q ∈ S.quotientAction.ker := hker ▸ Subgroup.mem_top q
      simp [MonoidHom.mem_ker.mp hq]
    have h := gWith_abelian_extension_le_of_action_cover N Q P.toSubgroup hP hcop A hcover
    have hA : Nat.card A = 1 := by simp [A]
    rw [hN, hQ, hA] at h
    exact h

private theorem gWith_order_two_hundred_forty_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 240 ≤ 136 := by
  have h := gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 4
  exact h.trans (Nat.add_le_add gWith_alternating_five_kernel_four_le
    gWith_symmetricFive_extensionOfKernelOrder_two_le)

private def HasNonsolvableQuotientOfOrder240 (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 240 ∧ ¬ Group.IsSolvable Q ∧ ExtensionOfKernelOrder 2 Q E

private theorem gWith_hasNonsolvableQuotientOfOrder240_le :
    gWith HasNonsolvableQuotientOfOrder240 480 ≤ 139264 := by
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le
    (fun Q => ¬ Group.IsSolvable Q) 2 240 1024
    (fun Q hQ _ => gWith_order_four_hundred_eighty_fixed_two_le Q hQ)
  exact h.trans (Nat.mul_le_mul_right _ gWith_order_two_hundred_forty_nonsolvable_le)

/-- There are at most 139,264 nonsolvable group classes of order 480. -/
theorem gWith_order_four_hundred_eighty_nonsolvable_le :
    gWith (fun E => ¬ Group.IsSolvable E) 480 ≤ 139264 := by
  apply (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans
    gWith_hasNonsolvableQuotientOfOrder240_le
  rintro _ ⟨E, ⟨hE, hn⟩, rfl⟩
  obtain ⟨N, hN, hc⟩ := exists_central_two_of_nonsolvable_order_four_hundred_eighty hE hn
  let : N.Normal := Subgroup.normal_of_le_center hN
  have hcard := N.card_mul_index
  rw [N.index_eq_card, hc, hE] at hcard
  have hq : Nat.card (E ⧸ N) = 240 := by omega
  have hns : ¬ Group.IsSolvable (E ⧸ N) := by
    intro h
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic N := isCyclic_of_prime_card hc
    exact hn ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨inferInstance, h⟩)
  have he : ExtensionOfKernelOrder 2 (E ⧸ N) E := by
    rw [← hc]
    exact extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
  exact ⟨E, ⟨hE, FiniteGrp.of (E ⧸ N), hq, hns, he⟩, rfl⟩

end Erdos1160

/--
info: 'Erdos1160.gWith_order_four_hundred_eighty_nonsolvable_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order_four_hundred_eighty_nonsolvable_le
