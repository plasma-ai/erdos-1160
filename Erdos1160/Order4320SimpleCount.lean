module

public import Erdos1160.Order4320FullFiveFusion
public import Erdos1160.Order4320SupportedRows
public import Erdos1160.Order4320CharacterArithmetic
import Erdos1160.ClassSquareCentralizerBound
import Erdos1160.Definitions

@[expose] public section

open Subgroup

namespace Erdos1160

theorem false_of_simple_order4320 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4320) : False := by
  classical
  let : Fintype G := Fintype.ofFinite _
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hp : Nat.Prime (Nat.card G) := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 4320)
    omega
  obtain ⟨x,t,hx,ht,hf,hc,hk,hd⟩ := Order4320.exists_full_five_involution hG hns
  let c := Nat.card (centralizer ({t} : Set G))
  have hsq := centralizer_sq_le_of_class_mul_coeff x t (hk.trans hc.symm)
  change c ^ 2 ≤ Nat.card G at hsq
  rw [hG] at hsq
  have h65 : c ≤ 65 := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left (show 66 ≤ c by omega) 2
    omega
  obtain ⟨R,hr,hn,hwd,hdd,hcong,hwt,htt,hscale,_⟩ :=
    Order4320.exists_supported_rows hG hns x t hx ht hf hc hk
  exact Order4320.false_of_supported_rows c R (hG ▸ (centralizer ({t} : Set G)).card_subgroup_dvd_card)
    hd (Nat.card_pos (α := centralizer ({t} : Set G))) h65 hr hn hwd hdd hcong hwt htt hscale

theorem gWith_order4320_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 4320 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 4320 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hi⟩
    let : IsSimpleGroup G := hi
    exact false_of_simple_order4320 hG
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order4320_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order4320_simple_eq_zero
