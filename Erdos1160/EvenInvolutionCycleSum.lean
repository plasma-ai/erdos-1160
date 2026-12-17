module

public import Erdos1160.WeightedCosetEvenInvolutions
import all Erdos1160.WeightedCosetInvolutionBound

@[expose] public section

open Subgroup Equiv MulAction Finset Erdos1160.WeightedCosets
open scoped Nat

namespace Erdos1160.Order12600

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem cycle_bound (d : ℕ) : Nat.card (EvenInvolutions d) ≤
    ∑ k : Fin (d/4+1), d.factorial / ((d-(2*k.val)*2)! * 2^(2*k.val) * (2*k.val)!) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ix (k : Fin (d/4+1)) : Fin (d/2+1) := ⟨2*k.val,by omega⟩
  let C (k : Fin (d/4+1)) := CycleType d (ix k)
  let enc (t : EvenInvolutions d) : (k : Fin (d/4+1)) × C k := by
    have he := Perm.cycleType_of_pow_prime_eq_one t.property.1
    have hc : t.val.cycleType.sum = t.val.cycleType.card*2 := by
      calc
        _ = (Multiset.replicate t.val.cycleType.card 2).sum := congrArg Multiset.sum he
        _ = _ := by simp
    have hsize := t.val.sum_cycleType_le
    rw [hc,Fintype.card_fin] at hsize
    have hsign := t.property.2
    rw [Perm.sign_of_cycleType,hc] at hsign
    have hj : t.val.cycleType.card = 2*(t.val.cycleType.card/2) := by
      obtain ⟨a,ha⟩ := (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hsign
      omega
    let k : Fin (d/4+1) := ⟨t.val.cycleType.card/2,by omega⟩
    refine ⟨k,t.val,?_⟩
    change t.val.cycleType = Multiset.replicate (2*(t.val.cycleType.card/2)) 2
    exact he.trans (congrArg (fun j => Multiset.replicate j 2) hj)
  have hinj : Function.Injective enc := fun _ _ hh => Subtype.ext
    (congrArg (fun e : (k : Fin (d/4+1)) × C k => e.2.val) hh)
  calc
    _ ≤ Nat.card ((k : Fin (d/4+1)) × C k) := Nat.card_le_card_of_injective enc hinj
    _ = ∑ k : Fin (d/4+1), Nat.card (C k) := Nat.card_sigma
    _ = ∑ k : Fin (d/4+1), d.factorial / ((d - (2*k.val)*2)! * 2^(2*k.val) * (2*k.val)!) :=
      Finset.sum_congr rfl (fun k _ => card_transposition_cycle_type d (ix k))



theorem card_even28 : Nat.card (EvenInvolutions 28) ≤ 8785301059346176 :=
  (cycle_bound 28).trans (by decide +kernel)

theorem card_even42 : Nat.card (EvenInvolutions 42) ≤ 1731830473132947644680907776 :=
  (cycle_bound 42).trans (by decide +kernel)

end Erdos1160.Order12600
