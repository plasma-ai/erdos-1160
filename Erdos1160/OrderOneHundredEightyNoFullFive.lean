module

public import Erdos1160.PrimeSylowElements
import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.GroupTheory.Transfer

/-!
# Sylow five subgroups at order one hundred eighty

A self-normalizing Sylow five subgroup would yield a normal subgroup of
order thirty-six by transfer. Its conjugation action fixes a Sylow three
subgroup of the complement and acts trivially on it by the fixed-point
congruence. This produces an element of order fifteen, which is impossible
when the elements of order five account for all elements outside the complement.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

private theorem exists_order_fifteen_of_normal_order_thirty_six {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 5)]
    (P : Sylow 5 G) (hP : Nat.card P = 5)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 36) :
    ∃ x : G, orderOf x = 15 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let c : P →* MulAut N := MulAut.conjNormal.comp (P : Subgroup G).subtype
  let : MulDistribMulAction P N := MulDistribMulAction.compHom N c
  let R : Sylow 3 N := Classical.choice inferInstance
  have hR : R.index = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) hN (by decide)).2
  have hnot : ¬ 5 ∣ Nat.card (Sylow 3 N) := by
    intro h
    exact (by decide : ¬ 5 ∣ 4) (h.trans (hR ▸ R.card_dvd_index))
  obtain ⟨Q, hQ⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 3 N) hnot
  have hQcard : Nat.card Q = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 4) hN (by decide)).1
  have hmem (a : P) (b : Q) : a • (b : N) ∈ (Q : Subgroup N) := by
    have hs : a • (Q : Subgroup N) = (Q : Subgroup N) :=
      congrArg Sylow.toSubgroup (hQ a)
    rw [← hs]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ b.property
  let : SMul P Q := ⟨fun a b => ⟨a • (b : N), hmem a b⟩⟩
  let : MulDistribMulAction P Q :=
    Subtype.coe_injective.mulDistribMulAction (Q : Subgroup N).subtype (fun _ _ => rfl)
  let F := FixedPoints.subgroup P Q
  have hdiv : Nat.card F ∣ 9 := hQcard ▸ F.card_subgroup_dvd_card
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints Q
  change Nat.card Q % 5 = Nat.card F % 5 at hmod
  rw [hQcard] at hmod
  have hle := Nat.le_of_dvd (by decide : 0 < 9) hdiv
  have hF : Nat.card F = 9 := by
    have hc : Nat.card F = 4 ∨ Nat.card F = 9 := by omega
    exact hc.resolve_left (fun h => (by decide : ¬ 4 ∣ 9) (h ▸ hdiv))
  have htop : F = ⊤ := F.eq_top_of_card_eq (hF.trans hQcard.symm)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [hQcard]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP])
  have hxF : x ∈ F := by rw [htop]; exact Subgroup.mem_top x
  have hfix : y • x = x := hxF y
  have he : (MulAut.conjNormal (H := N) (y : G) (x : N) : G) = ((x : N) : G) :=
    congrArg (fun z : Q => ((z : N) : G)) hfix
  rw [MulAut.conjNormal_apply] at he
  have hcomm : Commute (y : G) ((x : N) : G) := (mul_inv_eq_iff_eq_mul.mp he)
  have hxo : orderOf ((x : N) : G) = 3 :=
    (Subgroup.orderOf_coe (x : N)).trans ((Subgroup.orderOf_coe x).trans hx)
  have hyo : orderOf (y : G) = 5 := (Subgroup.orderOf_coe y).trans hy
  refine ⟨(y : G) * ((x : N) : G), ?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hyo, hxo]; decide), hyo, hxo]

/-- A group of order one hundred eighty cannot have thirty-six Sylow five subgroups. -/
theorem card_sylow_five_ne_thirty_six_of_card_one_hundred_eighty {G : Type*}
    [Group G] [Finite G] (hG : Nat.card G = 180) : Nat.card (Sylow 5 G) ≠ 36 := by
  intro hS
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := Classical.choice inferInstance
  have hcard (Q : Sylow 5 G) : Nat.card Q = 5 ∧ Q.index = 36 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 36) hG (by decide)
  let H := Subgroup.normalizer (P : Set G)
  have hidx : H.index = 36 := P.card_eq_index_normalizer.symm.trans hS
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
  have hN : Nat.card N = 36 := hcomp.index_eq_card.symm.trans (hcard P).2
  let A : Set G := {g | orderOf g = 5}
  have hA : 144 ≤ A.ncard := by
    change 144 ≤ Nat.card {g : G // orderOf g = 5}
    have h := sylow_card_mul_pred_le_card_orderOf (fun Q => (hcard Q).1)
    rw [hS] at h
    exact h
  have hN_eq : (N : Set G) = Aᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Aᶜ).toFinite
    · intro x hx horder
      exact (by decide : ¬ 5 ∣ 36) (hN ▸ horder ▸ N.orderOf_dvd_natCard hx)
    · rw [Set.ncard_compl, hG]
      change 180 - A.ncard ≤ Nat.card N
      rw [hN]
      omega
  obtain ⟨x, hx⟩ := exists_order_fifteen_of_normal_order_thirty_six P (hcard P).1 N hN
  have hxN : x ∈ N := by
    change x ∈ (N : Set G)
    rw [hN_eq]
    exact fun h => (by decide : 15 ≠ 5) (hx.symm.trans h)
  exact (by decide : ¬ 15 ∣ 36) (hN ▸ hx ▸ N.orderOf_dvd_natCard hxN)

/--
info: 'Erdos1160.card_sylow_five_ne_thirty_six_of_card_one_hundred_eighty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_sylow_five_ne_thirty_six_of_card_one_hundred_eighty

end Erdos1160
