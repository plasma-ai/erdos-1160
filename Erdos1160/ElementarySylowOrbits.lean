module

public import Erdos1160.ElementarySylowFixedPoints

/-! # Seven orbits in the degree-40 elementary Sylow action -/

@[expose] public section

open MulAction Subgroup Finset

namespace Erdos1160.Order25920

variable {G V : Type*} [Group G] [Finite G] [MulAction G V] [Finite V]

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Sum the element-fixed point counts to bound the number of Sylow orbits. -/
theorem elementary_sylow_seven_orbits [IsSimpleGroup G] (hG : Nat.card G = 25920)
    (hV : Nat.card V = 40) (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 ≤ H.index)
    (abelian : ∀ S : Sylow 3 G, IsMulCommutative S)
    (has : ∀ v : V, ∃ S : Sylow 3 G, S.toSubgroup ≤ stabilizer G v)
    (unique : ∀ (S : Sylow 3 G) (v w : V), S.toSubgroup ≤ stabilizer G v →
      S.toSubgroup ≤ stabilizer G w → v = w)
    (P : Sylow 3 G) (cube : ∀ z : P.toSubgroup, z ^ 3 = 1) : Nat.card (orbitRel.Quotient P V) ≤ 7 := by
  classical
  let := Fintype.ofFinite P.toSubgroup
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (orbitRel.Quotient P V)
  let (z : P.toSubgroup) := Fintype.ofFinite (fixedBy V z)
  have hp : Nat.card P = 81 := by rw [P.card_eq_multiplicity,hG]; decide +kernel
  have fp : Fintype.card P = 81 := (Nat.card_eq_fintype_card).symm.trans hp
  let f (z : P.toSubgroup) := Fintype.card (fixedBy V z)
  have hsum := sum_card_fixedBy_eq_card_orbits_mul_card_group P V
  change (∑ z : P.toSubgroup, f z) = _ at hsum
  have h1 : f 1 ≤ 40 := (Nat.card_eq_fintype_card (α := fixedBy V (1 : P.toSubgroup))).symm.le.trans
    ((Finite.card_subtype_le _).trans hV.le)
  have rest := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ 1)
  have h7 {z : P.toSubgroup} (hz : z ≠ 1) : f z ≤ 7 := by
    have ord := Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (cube z))
    have exactOrder := ord.resolve_left (fun h => hz (orderOf_eq_one_iff.mp h))
    exact (Nat.card_eq_fintype_card (α := fixedBy V z)).symm.le.trans
      (fixedBy_seven_of_unique_sylow hG hV large abelian has unique P z exactOrder)
  have cap := Finset.sum_le_sum (s := Finset.univ.erase (1 : P.toSubgroup)) (fun z hz => h7 (Finset.mem_erase.mp hz).1)
  simp only [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card] at cap
  rw [fp,← Nat.card_eq_fintype_card] at hsum
  change Nat.card (Quotient (orbitRel P V)) ≤ 7
  change _ ≤ (Nat.card P.toSubgroup - 1) * 7 at cap
  rw [hp] at cap
  rw [← rest] at hsum
  omega

end Erdos1160.Order25920
