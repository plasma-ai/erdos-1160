module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.RestrictedQuotientExtensionCount
import all Erdos1160.DihedralBinaryKernelCount
import Erdos1160.IndexTwoPrimeActions
import Erdos1160.OrderNinety
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SplitActionCount
import Erdos1160.SylowCore

/-!
# Groups of order 360 with a normal subgroup of order four

An action of the quotient on the kernel kills its normal order-five subgroup.
The induced action factors through a group of order eighteen, which has rank
at most three. Restriction to a Sylow two subgroup of the original quotient
then bounds the number of extensions for each action.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem card_actions_on_four_at_ninety_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 4) (hQ : Nat.card Q = 90) :
    Nat.card (Q →* MulAut N) ≤ 216 := by
  obtain ⟨T, hTnormal, hT⟩ := exists_normal_five_of_card_ninety hQ
  let : T.Normal := hTnormal
  let : Finite (MulAut N) := Finite.of_injective
    (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) ∣ 6 :=
    card_mulAut_prime_square_dvd Nat.prime_two hN
  have hkill (f : Q →* MulAut N) : T ≤ f.ker := by
    intro x hx
    have h5 : orderOf (f x) ∣ 5 := (orderOf_map_dvd f x).trans (hT ▸ T.orderOf_dvd_natCard hx)
    have h6 : orderOf (f x) ∣ 6 := (orderOf_dvd_natCard (f x)).trans hAut
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide) h5 h6))
  let : Finite ((Q ⧸ T) →* MulAut N) := Finite.of_injective
    (fun f : (Q ⧸ T) →* MulAut N => (f : (Q ⧸ T) → MulAut N)) DFunLike.coe_injective
  let lift (f : Q →* MulAut N) : (Q ⧸ T) →* MulAut N := QuotientGroup.lift T f (hkill f)
  have hlift : Function.Injective lift := by
    intro f g he
    exact MonoidHom.ext fun x => DFunLike.congr_fun he (QuotientGroup.mk' T x)
  have hquot : Nat.card (Q ⧸ T) = 18 := by
    rw [← T.index_eq_card, T.index_eq_card_div, hQ, hT]
  have hrank : Group.rank (Q ⧸ T) ≤ 3 := by
    obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset (Q ⧸ T))
    have hlen : (18 : ℕ).primeFactorsList.length = 3 := by decide +kernel
    exact (Group.rank_le hs).trans (by simpa [hquot, hlen] using hcard)
  calc
    _ ≤ Nat.card ((Q ⧸ T) →* MulAut N) := Nat.card_le_card_of_injective lift hlift
    _ ≤ Nat.card (MulAut N) ^ Group.rank (Q ⧸ T) := card_monoidHom_le_card_pow_rank
    _ ≤ 6 ^ Group.rank (Q ⧸ T) := Nat.pow_le_pow_left (Nat.le_of_dvd (by decide) hAut) _
    _ ≤ 216 := Nat.pow_le_pow_right (by decide : 0 < 6) hrank

private theorem order_four_extensions_of_ninety_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 90) :
    gWith (ExtensionOfKernelOrder 4 Q) 360 ≤ 1728 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  have ⟨hP, hidx⟩ : Nat.card P = 2 ^ 1 ∧ P.index = 45 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 45) hQ (by decide)
  have h := gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q)) 4 360 864
  refine (h (fun N N' E e hS => ⟨changeKernel e hS.some⟩) ?_).trans_eq ?_
  · intro N hN
    let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
    have hbound := gWith_abelian_extension_le_of_action_cover N Q (p := 2) (n := 1)
      (P : Subgroup Q) hP (by rw [hN, hidx]; decide) Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
    rw [Nat.card_coe_set_eq, Set.ncard_univ, hN, hQ] at hbound
    change gWith (fun E => Nonempty (GroupExtension N E Q)) 360 ≤
      Nat.card (Q →* MulAut N) * 4 at hbound
    exact hbound.trans (Nat.mul_le_mul_right 4 (card_actions_on_four_at_ninety_le N Q hN hQ))
  · rw [show g 4 = 2 from g_prime_sq Nat.prime_two]

/-- At most 17,280 classes of order 360 have a normal subgroup of order four. -/
theorem gWith_normal_four_order_three_hundred_sixty_le_17280 :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 360 ≤ 17280 := by
  let A (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4
  let B (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 90 ∧ True ∧ ExtensionOfKernelOrder 4 Q G
  have hcover : classesWith A 360 ⊆ classesWith B 360 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 90 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
  have hB := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    4 90 1728 (fun Q hQ _ => order_four_extensions_of_ninety_le Q hQ)
  have hg : gWith (fun _ => True) 90 = g 90 := by simp [gWith, g]
  rw [hg] at hB
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hB.trans (Nat.mul_le_mul_right 1728 g_ninety_le_ten))

/-- The sharper order-90 count also supplies the original bound for kernels of order four. -/
theorem gWith_normal_four_order_three_hundred_sixty_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 360 ≤ 155520 :=
  gWith_normal_four_order_three_hundred_sixty_le_17280.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_four_order_three_hundred_sixty_le_17280' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_four_order_three_hundred_sixty_le_17280

/-- info: 'Erdos1160.gWith_normal_four_order_three_hundred_sixty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_four_order_three_hundred_sixty_le
