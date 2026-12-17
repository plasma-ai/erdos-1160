module

public import Erdos1160.Order10944FixedPoints
import Mathlib.GroupTheory.Perm.Centralizer

public section

open Equiv Subgroup Finset
namespace Erdos1160.Order10944

abbrev Ambient := Perm (Fin 57)
abbrev Normalizer (s : Ambient) := normalizer (zpowers s : Set Ambient)
abbrev Three (s : Ambient) := {u : Normalizer s // orderOf (u.val : Ambient) = 3 ∧
  Nat.card (Function.fixedPoints u.val) ≤ 3}
abbrev Code (s : Ambient) := Σ u : Three s, centralizer ({u.val.val} : Set Ambient)

local instance order10944MarkCountPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order10944MarkCountPrime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem cycle_type (s : Ambient) (hs : orderOf s = 19) (hfree : ∀ x, s x ≠ x) :
    s.cycleType = Multiset.replicate 3 19 := by
  classical
  have hem : IsEmpty (Function.fixedPoints s) := ⟨fun x => hfree x.val x.property⟩
  have hfix := Perm.card_fixedPoints s
  rw [Fintype.card_of_isEmpty, Fintype.card_fin] at hfix
  have hsum := s.sum_cycleType_le
  rw [Fintype.card_fin] at hsum
  have htype := Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have h : s.cycleType.sum = 57 := by omega
  rw [htype, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at h
  simpa only [show s.cycleType.card = 3 by omega] using htype

private theorem normalizer_card (s : Ambient) (hs : orderOf s = 19)
    (ht : s.cycleType = Multiset.replicate 3 19) : Nat.card (Normalizer s) ≤ 740772 := by
  classical
  let C := zpowers s
  let f := C.normalizerMonoidHom
  have hc : Nat.card (centralizer ({s} : Set Ambient)) = 19 ^ 3 * Nat.factorial 3 := by
    rw [Perm.nat_card_centralizer, ht, Fintype.card_fin]
    decide +kernel
  have hk : Nat.card f.ker = 19 ^ 3 * Nat.factorial 3 := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (subgroupOfEquivOfLe (centralizer_le_normalizer (C : Set Ambient))).toEquiv]
    change Nat.card (centralizer ((zpowers s : Subgroup Ambient) : Set Ambient)) = _
    rw [zpowers_eq_closure, centralizer_closure, hc]
  have hC : Nat.card C = 19 := (Nat.card_zpowers s).trans hs
  have ha : Nat.card (MulAut C) = 18 := by
    let : IsCyclic C := isCyclic_of_prime_card hC
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime (by decide : Nat.Prime 19)]
  have h := f.range.card_le_card_group
  rw [ha] at h
  change Nat.card (normalizer (C : Set Ambient)) ≤ 740772
  rw [← Subgroup.card_ker_mul_card_range f, hk]
  exact (Nat.mul_le_mul_left _ h).trans_eq (by decide)

private theorem centralizer_card (u : Ambient) (hu : orderOf u = 3)
    (hf : Nat.card (Function.fixedPoints u) ≤ 3) :
    Nat.card (centralizer ({u} : Set Ambient)) ≤ 141383412854531380076544000 := by
  classical
  have ht := Perm.cycleType_of_pow_prime_eq_one (hu ▸ pow_orderOf_eq_one u)
  have hle := u.sum_cycleType_le
  rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Fintype.card_fin] at hf
  rw [Fintype.card_fin] at hle
  have hsum : u.cycleType.sum = u.cycleType.card * 3 := by
    conv_lhs => rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have hnum : u.cycleType.card = 18 ∨ u.cycleType.card = 19 := by omega
  rw [Perm.nat_card_centralizer, Fintype.card_fin, ht]
  rcases hnum with h | h <;> rw [h] <;> decide +kernel

theorem code_card (s : Ambient) (hs : orderOf s = 19) (ht : s.cycleType = Multiset.replicate 3 19) :
    Nat.card (Code s) ≤ 104732873507076919482061651968000 := by
  classical
  let : Fintype (Three s) := Fintype.ofFinite _
  have hn : Nat.card (Three s) ≤ 740772 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (normalizer_card s hs ht)
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Three s, 141383412854531380076544000 :=
      sum_le_sum fun u _ => centralizer_card u.val.val u.property.1 u.property.2
    _ = Nat.card (Three s) * 141383412854531380076544000 := by simp [Nat.card_eq_fintype_card]
    _ ≤ 104732873507076919482061651968000 := Nat.mul_le_mul_right _ hn

end Erdos1160.Order10944
