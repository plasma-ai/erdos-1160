module

public import Erdos1160.Order1344SmallQuotientActions
public import Erdos1160.AbelianExtensionSylowCount
import Erdos1160.OrderFourAndSix
import Erdos1160.PrimeSquareAutOrder

/-!
# Small elementary kernels at order 1344

Actions on an order-four kernel kill the Sylow seven subgroups.
The remaining lifts are counted on the Sylow two subgroup of the quotient.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- An order-two kernel over a quotient with Sylow two order `2^a`
contributes at most the binary triangular relator count. -/
theorem gWith_extensionOfKernelOrder_two_le_relator {Q : Type} [Group Q] [Finite Q]
    {a m : ℕ} (hm : Odd m) (hQ : Nat.card Q = 2 ^ a * m) :
    gWith (ExtensionOfKernelOrder 2 Q) (2 * Nat.card Q) ≤ 2 ^ (a + 1).choose 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := Multiplicative (ZMod 2)
  let P : Sylow 2 Q := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := a) (k := m) hQ hm.not_two_dvd_nat
  have hN : Nat.card N = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic N := isCyclic_of_prime_card hN
  have hAut : Nat.card (MulAut N) = 1 := by
    rw [IsCyclic.card_mulAut, hN]
    decide
  let : Subsingleton (MulAut N) := Finite.card_le_one_iff_subsingleton.mp hAut.le
  have hA : Nat.card (Set.univ : Set (Q →* MulAut N)) = 1 := by
    let : Nonempty (Set.univ : Set (Q →* MulAut N)) := ⟨⟨1, Set.mem_univ _⟩⟩
    let : Subsingleton (Q →* MulAut N) := ⟨fun f g => DFunLike.ext _ _ fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  have hcop : (Nat.card N).Coprime (P : Subgroup Q).index := by
    rw [hN, hi]
    exact Nat.coprime_two_left.mpr hm
  have hb := gWith_abelian_extension_le_of_action_cover N Q (P : Subgroup Q) hP hcop
    Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
  have hp : ExtensionOfKernelOrder 2 Q = fun E : FiniteGrp.{0} => Nonempty (GroupExtension N E Q) := by
    funext E
    apply propext
    constructor
    · rintro ⟨K, hK, ⟨R⟩⟩
      exact ⟨changeKernel (mulEquivOfPrimeCardEq hN hK) R⟩
    · rintro ⟨R⟩
      exact ⟨FiniteGrp.of N, hN, ⟨R⟩⟩
  rw [hp]
  simpa only [hN, hA, one_mul] using hb

private theorem gWith_kernel_four_le_of_acts {Q : Type} [Group Q] [Finite Q]
    [Fact (Nat.Prime 7)] (T : Sylow 7 Q) (hT : Nat.card T = 7)
    {a m B : ℕ} (hm : Odd m) (hQ : Nat.card Q = 2 ^ a * m)
    (hB : ∀ (N : Type) [Group N] [Finite N], Nat.card N = 4 →
      Nat.card {f : Q →* MulAut N // (T : Subgroup Q) ≤ f.ker} ≤ B) :
    gWith (ExtensionOfKernelOrder 4 Q) (4 * Nat.card Q) ≤ 2 * (B * 4 ^ (a + 1).choose 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := a) (k := m) hQ hm.not_two_dvd_nat
  have hbound : gWith (ExtensionOfKernelOrder 4 Q) (4 * Nat.card Q) ≤
      g 4 * (B * 4 ^ (a + 1).choose 2) := by
    apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q))
    · rintro _ _ _ e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro N hN
      let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq
        (p := 2) (by simpa only [Nat.reducePow] using hN)
      let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
      have hcop : (Nat.card N).Coprime (P : Subgroup Q).index := by
        rw [hN, hi, show 4 = 2 ^ 2 by decide]
        exact (Nat.coprime_two_left.mpr hm).pow_left _
      let A : Set (Q →* MulAut N) := {f | (T : Subgroup Q) ≤ f.ker}
      have hAut : Nat.card (MulAut N) ∣ 6 := by
        simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] using
          card_mulAut_prime_square_dvd Nat.prime_two (K := N) hN
      let : Finite (MulAut N) := Finite.of_injective
        (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
      have hb := gWith_abelian_extension_le_of_action_cover N Q (P : Subgroup Q) hP hcop A
        (fun E S => ⟨1, by
          change (T : Subgroup Q) ≤ ((MulAut.conj 1).toMonoidHom.comp S.quotientAction).ker
          intro q hq
          have hd : orderOf q ∣ 7 := hT ▸ T.toSubgroup.orderOf_dvd_natCard hq
          have hm : orderOf (S.quotientAction q) ∣ 7 :=
            (orderOf_map_dvd S.quotientAction q).trans hd
          have hn : orderOf (S.quotientAction q) ∣ 6 := (_root_.orderOf_dvd_natCard _).trans hAut
          have hv : S.quotientAction q = 1 :=
            orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 7 6) hm hn)
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hv, map_one]⟩)
      rw [hN] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (hB N hN))
  simpa only [g_four] using hbound

/-- The order-four kernel with quotient of order 336 needs at most eighteen
actions and ten relator defects. -/
theorem gWith_order1344_kernel_four_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 336)
    (hc : Nat.card (Sylow 7 Q) = 8) :
    gWith (ExtensionOfKernelOrder 4 Q) 1344 ≤ 2 * (18 * 4 ^ 10) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let T : Sylow 7 Q := default
  have hT : Nat.card T = 7 := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul T
      (a := 1) (k := 48) hQ (by decide)).1
  have hb := gWith_kernel_four_le_of_acts T hT (a := 4) (m := 21) (B := 18)
    (by decide) hQ (fun N _ _ hN => by
      let : Finite (MulAut N) := Finite.of_injective
        (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
      apply card_hom_kill_seven_three_hundred_thirty_six_le T hQ hc
      simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] using
        card_mulAut_prime_square_dvd Nat.prime_two (K := N) hN)
  simpa only [hQ, Nat.reduceMul, Nat.reduceAdd, show (5 : ℕ).choose 2 = 10 by decide] using hb

/-- At order 672, a quotient of order 168 with eight Sylow seven subgroups
needs at most six actions on a kernel of order four. -/
theorem gWith_order672_kernel_four_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 168)
    (hc : Nat.card (Sylow 7 Q) = 8) :
    gWith (ExtensionOfKernelOrder 4 Q) 672 ≤ 2 * (6 * 4 ^ 6) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let T : Sylow 7 Q := default
  have hT : Nat.card T = 7 := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul T
      (a := 1) (k := 24) hQ (by decide)).1
  have hb := gWith_kernel_four_le_of_acts T hT (a := 3) (m := 21) (B := 6)
    (by decide) hQ (fun N _ _ hN => by
      let : Finite (MulAut N) := Finite.of_injective
        (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
      have hd : Nat.card (MulAut N) ∣ 6 := by
        simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] using
          card_mulAut_prime_square_dvd Nat.prime_two (K := N) hN
      exact (card_hom_kill_seven_one_hundred_sixty_eight_le T hQ hc).trans (Nat.le_of_dvd
        (by decide) hd))
  simpa only [hQ, Nat.reduceMul, Nat.reduceAdd, show (4 : ℕ).choose 2 = 6 by decide] using hb

end Erdos1160

/-- info: 'Erdos1160.gWith_order1344_kernel_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1344_kernel_four_le
