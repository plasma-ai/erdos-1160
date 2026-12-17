module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.RestrictedQuotientExtensionCount

import Erdos1160.OrderOneHundredEighty
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SplitActionCount
import Erdos1160.SylowCore

import all Erdos1160.DihedralBinaryKernelCount

/-!
# Normal subgroups of order four at order 720

The quotient has at most five generators. Restriction to its Sylow two
subgroup bounds the extension count for each action.
-/

@[expose] public section

namespace Erdos1160

private theorem card_actions_on_four_at_one_hundred_eighty_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 4) (hQ : Nat.card Q = 180) :
    Nat.card (Q →* MulAut N) ≤ 7776 := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) ≤ 6 :=
    Nat.le_of_dvd (by decide) (card_mulAut_prime_square_dvd Nat.prime_two hN)
  have hrank : Group.rank Q ≤ 5 := by
    obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset Q)
    have hlen : (180 : ℕ).primeFactorsList.length = 5 := by decide +kernel
    exact (Group.rank_le hs).trans (by simpa [hQ, hlen] using hcard)
  calc
    _ ≤ Nat.card (MulAut N) ^ Group.rank Q := card_monoidHom_le_card_pow_rank
    _ ≤ 6 ^ Group.rank Q := Nat.pow_le_pow_left hAut _
    _ ≤ 7776 := Nat.pow_le_pow_right (by decide : 0 < 6) hrank

private theorem order720_fixed_four_extensions_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 180) : gWith (ExtensionOfKernelOrder 4 Q) 720 ≤ 995328 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  have ⟨hP, hidx⟩ : Nat.card P = 2 ^ 2 ∧ P.index = 45 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 45) hQ (by decide)
  have h := gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q)) 4 720 497664
  refine (h (fun N N' E e hS => ⟨changeKernel e hS.some⟩) ?_).trans_eq ?_
  · intro N hN
    let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
    have hbound := gWith_abelian_extension_le_of_action_cover N Q (p := 2) (n := 2)
      (P : Subgroup Q) hP (by rw [hN, hidx]; decide) Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
    rw [Nat.card_coe_set_eq, Set.ncard_univ, hN, hQ] at hbound
    change gWith (fun E => Nonempty (GroupExtension N E Q)) 720 ≤
      Nat.card (Q →* MulAut N) * 64 at hbound
    exact hbound.trans (Nat.mul_le_mul_right 64 (card_actions_on_four_at_one_hundred_eighty_le N Q hN hQ))
  · rw [show g 4 = 2 from g_prime_sq Nat.prime_two]

/-- A normal subgroup of order four contributes at most 200,060,928 classes
at order 720. -/
theorem gWith_order720_normal_four_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 720 ≤
      200060928 := by
  let A (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4
  let B (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 180 ∧ True ∧ ExtensionOfKernelOrder 4 Q G
  have hcover : classesWith A 720 ⊆ classesWith B 720 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 180 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
  have hB := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    4 180 995328 (fun Q hQ _ => order720_fixed_four_extensions_le Q hQ)
  have hg : gWith (fun _ => True) 180 = g 180 := by simp [gWith, g]
  rw [hg] at hB
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hB.trans (Nat.mul_le_mul_right 995328 g_one_hundred_eighty_le))

end Erdos1160

/-- info: 'Erdos1160.gWith_order720_normal_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order720_normal_four_le
