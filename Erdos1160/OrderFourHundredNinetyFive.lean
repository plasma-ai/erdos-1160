module

public import Erdos1160.PrimeCofactor
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.PrimeSquareAndFifteen
import Erdos1160.PrimeSylowElements
import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order four hundred ninety-five

A self-normalizing Sylow eleven subgroup would have a normal complement
of order forty-five by transfer. Its action fixes an order-nine Sylow
three subgroup of the complement pointwise. An element of order
thirty-three then contradicts the count of elements outside the
complement.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

private theorem exists_order_thirty_three_of_normal_order_forty_five {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 11)]
    (P : Sylow 11 G) (hP : Nat.card P = 11)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 45) :
    ∃ x : G, orderOf x = 33 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let c : P →* MulAut N := MulAut.conjNormal.comp (P : Subgroup G).subtype
  let : MulDistribMulAction P N := MulDistribMulAction.compHom N c
  let R : Sylow 3 N := Classical.choice inferInstance
  have hR : R.index = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) hN (by decide)).2
  have hnot : ¬ 11 ∣ Nat.card (Sylow 3 N) := by
    intro h
    exact (by decide : ¬ 11 ∣ 5) (h.trans (hR ▸ R.card_dvd_index))
  obtain ⟨Q, hQ⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 3 N) hnot
  have hQcard : Nat.card Q = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 5) hN (by decide)).1
  have hmem (a : P) (b : Q) : a • (b : N) ∈ (Q : Subgroup N) := by
    have hs : a • (Q : Subgroup N) = (Q : Subgroup N) :=
      congrArg Sylow.toSubgroup (hQ a)
    rw [← hs]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ b.property
  let : SMul P Q := ⟨fun a b => ⟨a • (b : N), hmem a b⟩⟩
  let : MulDistribMulAction P Q :=
    Subtype.coe_injective.mulDistribMulAction (Q : Subgroup N).subtype (fun _ _ => rfl)
  let F := FixedPoints.subgroup P Q
  have hle : Nat.card F ≤ Nat.card Q := Nat.card_le_card_of_injective F.subtype Subtype.val_injective
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints Q
  change Nat.card Q % 11 = Nat.card F % 11 at hmod
  have hF : Nat.card F = Nat.card Q := by omega
  have htop := F.eq_top_of_card_eq hF
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [hQcard]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := P) 11 (by rw [hP])
  have hxF : x ∈ F := by
    rw [htop]
    exact Subgroup.mem_top x
  have hfix : y • x = x := hxF y
  have he : (MulAut.conjNormal (H := N) (y : G) (x : N) : G) = ((x : N) : G) :=
    congrArg (fun z : Q => ((z : N) : G)) hfix
  rw [MulAut.conjNormal_apply] at he
  have hcomm : Commute (y : G) ((x : N) : G) := mul_inv_eq_iff_eq_mul.mp he
  have hxo : orderOf ((x : N) : G) = 3 :=
    (Subgroup.orderOf_coe (x : N)).trans ((Subgroup.orderOf_coe x).trans hx)
  have hyo : orderOf (y : G) = 11 := (Subgroup.orderOf_coe y).trans hy
  refine ⟨(y : G) * ((x : N) : G), ?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hyo, hxo]; decide), hyo, hxo]

/-- Every group of order four hundred ninety-five has a normal Sylow eleven subgroup. -/
theorem exists_normal_eleven_of_card_four_hundred_ninety_five {G : Type*}
    [Group G] [Finite G] (hG : Nat.card G = 495) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := Classical.choice inferInstance
  have hcard (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 45 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 45) hG (by decide)
  let d := Nat.card (Sylow 11 G)
  have hd : d ∣ 45 := (hcard P).2 ▸ P.card_dvd_index
  have hle : d ≤ 45 := Nat.le_of_dvd (by decide) hd
  have hm := card_sylow_modEq_one 11 G
  change d % 11 = 1 at hm
  have hn12 : d ≠ 12 := fun h => (by decide : ¬ 12 ∣ 45) (h ▸ hd)
  have hn23 : d ≠ 23 := fun h => (by decide : ¬ 23 ∣ 45) (h ▸ hd)
  have hn34 : d ≠ 34 := fun h => (by decide : ¬ 34 ∣ 45) (h ▸ hd)
  have hs : d = 1 ∨ d = 45 := by omega
  rcases hs with hs | hs
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp hs.le
    exact ⟨P, P.normal_of_subsingleton, (hcard P).1⟩
  exfalso
  let H := Subgroup.normalizer (P : Set G)
  have hidx : H.index = 45 := P.card_eq_index_normalizer.symm.trans hs
  have hH := H.card_mul_index
  rw [hidx, hG] at hH
  have hEq : (P : Subgroup G) = H :=
    Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [(hcard P).1]; omega)
  let : IsCyclic P := isCyclic_of_prime_card (hcard P).1
  have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
    rw [← hEq]
    exact Subgroup.le_centralizer (H := (P : Subgroup G))
  let N := (MonoidHom.transferSylow P hcentral).ker
  have hcomp : N.IsComplement' (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hcentral
  have hN : Nat.card N = 45 := hcomp.index_eq_card.symm.trans (hcard P).2
  let A : Set G := {g | orderOf g = 11}
  have hA : 450 ≤ A.ncard := by
    change 450 ≤ Nat.card {g : G // orderOf g = 11}
    have h := sylow_card_mul_pred_le_card_orderOf (fun Q => (hcard Q).1)
    rw [show Nat.card (Sylow 11 G) = 45 from hs] at h
    exact h
  have hN_eq : (N : Set G) = Aᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Aᶜ).toFinite
    · intro x hx horder
      exact (by decide : ¬ 11 ∣ 45) (hN ▸ horder ▸ N.orderOf_dvd_natCard hx)
    · rw [Set.ncard_compl, hG]
      change 495 - A.ncard ≤ Nat.card N
      rw [hN]
      omega
  obtain ⟨x, hx⟩ := exists_order_thirty_three_of_normal_order_forty_five P (hcard P).1 N hN
  have hxN : x ∈ N := by
    change x ∈ (N : Set G)
    rw [hN_eq]
    exact fun h => (by decide : 33 ≠ 11) (hx.symm.trans h)
  exact (by decide : ¬ 33 ∣ 45) (hN ▸ hx ▸ N.orderOf_dvd_natCard hxN)

private theorem g_forty_five_le_eighteen : g 45 ≤ 18 := by
  have h : g (5 * 9) ≤ 9 * g 9 := by
    apply g_prime_mul_le_of_unique_sylow_count Nat.prime_five (by decide : Nat.Coprime 5 9)
    intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
    change d % 5 = 1 at hm
    have hne : d ≠ 6 := fun h => (by decide : ¬ 6 ∣ 9) (h ▸ hd)
    omega
  simpa only [g_nine] using h

private theorem card_order_forty_five_actions_on_eleven_le [Fact (Nat.Prime 11)]
    (G : FiniteGrp.{0}) (hG : Nat.card G = 45) :
    Nat.card (G →* MulAut (CyclicPrime 11)) ≤ 5 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q : Sylow 3 G := Classical.choice inferInstance
  have hQ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 5) hG (by decide)
  have hc : (Nat.card Q).Coprime (11 - 1) := by rw [hQ.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 11 (Q : Subgroup G) hc).trans_eq hQ.2

/-- There are at most ninety classes of groups of order four hundred ninety-five. -/
theorem g_four_hundred_ninety_five_le : g 495 ≤ 90 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 495} =
      {G : FiniteGrp.{0} | Nat.card G = 495 ∧ HasNormalPrime 11 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_eleven_of_card_four_hundred_ninety_five h⟩, And.left⟩
  calc
    g 495 = gWith (HasNormalPrime 11) 495 := by
      unfold g gWith
      rw [horders]
    _ ≤ 5 * g 45 := normal_prime_classes_le_of_actions_le 11 45 5 (by decide)
      card_order_forty_five_actions_on_eleven_le
    _ ≤ 90 := Nat.mul_le_mul_left 5 g_forty_five_le_eighteen

/--
info: 'Erdos1160.exists_normal_eleven_of_card_four_hundred_ninety_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_eleven_of_card_four_hundred_ninety_five

/--
info: 'Erdos1160.g_four_hundred_ninety_five_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_ninety_five_le

end Erdos1160
