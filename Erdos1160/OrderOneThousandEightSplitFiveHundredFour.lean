module

public import Erdos1160.NormalPrime
public import Erdos1160.SplitActionCount

import Erdos1160.GroupExtensionRank
import Erdos1160.OrderFiveHundredFourDegreeNine
import Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import Erdos1160.OrderFiveHundredFourSimpleSylow
import Erdos1160.OrderFiveHundredFourSimpleTwo
import Erdos1160.RestrictedKernelCount

/-!
# Split extensions of a simple order-504 group by a group of order two

The nine Sylow two subgroups give a faithful permutation action of the
automorphism group. Its Sylow two subgroup size bounds the number of
split extension classes for each simple kernel.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- A split extension of a simple order-504 group by the cyclic group of order two. -/
def HasSimpleFiveHundredFourSplit (G : FiniteGrp.{0}) : Prop :=
  ∃ K : FiniteGrp.{0}, Nat.card K = 504 ∧ IsSimpleGroup K ∧
    HasSplitPresentation K (FiniteGrp.of (CyclicPrime 2)) G

private theorem card_sylow_two_aut_simple_order_five_hundred_four_le
    {H : Type*} [Group H] [Finite H] [IsSimpleGroup H] [Fact (Nat.Prime 2)]
    (hH : Nat.card H = 504) (S : Sylow 2 (MulAut H)) : Nat.card S ≤ 128 := by
  let : Finite (MulAut H) := Finite.of_injective (fun e : MulAut H => (e : H → H))
    DFunLike.coe_injective
  let ρ := MulAction.toPermHom H (Sylow 2 H)
  have hsylow := order_five_hundred_four_simple_card_sylow_two hH
  have hρ : Function.Injective ρ := by
    apply (MonoidHom.ker_eq_bot_iff ρ).mp
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker).resolve_right ?_
    intro htop
    have hsub : Subsingleton (Sylow 2 H) := ⟨fun P Q => by
      obtain ⟨x, hx⟩ := exists_smul_eq H P Q
      have hxker : x ∈ ρ.ker := by rw [htop]; exact Subgroup.mem_top x
      have hfix : x • P = P :=
        congrArg (fun e : Equiv.Perm (Sylow 2 H) => e P) (MonoidHom.mem_ker.mp hxker)
      exact hfix.symm.trans hx⟩
    have hsmall := Finite.card_le_one_iff_subsingleton.mpr hsub
    rw [hsylow] at hsmall
    omega
  let ψ := MulAction.toPermHom (MulAut H) (Sylow 2 H)
  have hψ : Function.Injective ψ := by
    apply (MonoidHom.ker_eq_bot_iff ψ).mp
    apply le_antisymm _ bot_le
    intro a ha
    change a = 1
    have hfix (P : Sylow 2 H) : a • P = P :=
      congrArg (fun e : Equiv.Perm (Sylow 2 H) => e P) (MonoidHom.mem_ker.mp ha)
    apply MulEquiv.ext
    intro x
    change a x = x
    apply hρ
    apply Equiv.ext
    intro P
    change a x • P = x • P
    have hcomp : a * MulAut.conj x = MulAut.conj (a x) * a := by
      apply MulEquiv.ext
      intro y
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
    calc
      _ = MulAut.conj (a x) • P := rfl
      _ = MulAut.conj (a x) • (a • P) := by rw [hfix]
      _ = a • (MulAut.conj x • P) := by rw [← mul_smul, ← mul_smul, hcomp]
      _ = x • P := hfix _
  have hdiv := Subgroup.card_dvd_of_injective (ψ.comp S.toSubgroup.subtype)
    (hψ.comp S.toSubgroup.subtype_injective)
  have hperm : Nat.card (Equiv.Perm (Sylow 2 H)) = 362880 := by
    rw [Nat.card_perm, hsylow]
    decide
  rw [hperm] at hdiv
  obtain ⟨a, ha⟩ := S.isPGroup'.exists_card_eq
  rw [ha] at hdiv ⊢
  have hbound := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 362880 ≠ 0)).mp hdiv
  exact Nat.pow_le_pow_right (by decide)
    (hbound.trans (by decide +kernel : (362880 : ℕ).factorization 2 ≤ 7))

private theorem simple_five_hundred_four_classes_le_311040 :
    gWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 504 ≤ 311040 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hcov : classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 504 ⊆
      classesWith HasThirtySixSylowSevenDegreeNine 504 := by
    rintro _ ⟨G, ⟨hG, hS⟩, rfl⟩
    let : IsSimpleGroup G := hS
    have h := has_thirty_six_sylow_seven_degree_nine_of_simple G
      (order_five_hundred_four_simple_card_sylow_two hG)
      (order_five_hundred_four_simple_card_sylow_seven hG)
    exact ⟨G, ⟨hG, h⟩, rfl⟩
  exact (Set.ncard_le_ncard hcov (classesWith_finite _ _)).trans
    order_five_hundred_four_degree_nine_classes_le_311040

/-- The simple-kernel split extensions contribute at most 39,813,120 classes. -/
theorem simple_five_hundred_four_split_order_one_thousand_eight_le :
    gWith HasSimpleFiveHundredFourSplit 1008 ≤ 39813120 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := FiniteGrp.of (CyclicPrime 2)
  have hQ : Nat.card Q = 2 := by
    change Nat.card (CyclicPrime 2) = 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hQrank : Group.rank Q ≤ 1 := by
    change Group.rank (CyclicPrime 2) ≤ 1
    exact rank_le_one_of_isCyclic
  refine (gWith_by_restricted_kernel_le (fun K => IsSimpleGroup K)
    (fun K G => HasSplitPresentation K Q G) 504 1008 128 ?_ ?_).trans
      (Nat.mul_le_mul_right 128 simple_five_hundred_four_classes_le_311040)
  · rintro K K' G e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' e.symm (MulEquiv.refl Q))⟩⟩
  · intro K hK hS
    let : IsSimpleGroup K := hS
    let : Finite (MulAut K) := Finite.of_injective (fun e : MulAut K => (e : K → K))
      DFunLike.coe_injective
    let S : Sylow 2 (MulAut K) := default
    have hQpow : IsPGroup 2 Q := IsPGroup.of_card (n := 1) (hQ.trans (pow_one 2).symm)
    simpa only [pow_one] using gWith_split_le_of_sylow_aut K Q 1008 128 1
      hQpow hQrank S (card_sylow_two_aut_simple_order_five_hundred_four_le hK S) (by decide)

end Erdos1160

/--
info: 'Erdos1160.simple_five_hundred_four_split_order_one_thousand_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_five_hundred_four_split_order_one_thousand_eight_le
