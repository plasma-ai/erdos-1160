module

public import Erdos1160.BoundedOddHallCoreCount
public import Erdos1160.SolvableRadicalQuotient
import Erdos1160.SolvableOddHall
import OddOrder.FeitThompson

/-! # Lifting an odd Hall subgroup of the actual radical quotient -/

@[expose] public section

namespace Erdos1160

/-- The group contains a subgroup of its full odd order. -/
def HasTerminalOddHall (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, Nat.card H = oddPart (Nat.card G)

theorem hasTerminalOddHall_of_equiv {G D : Type*} [Group G] [Group D] (e : G ≃* D)
    (h : HasTerminalOddHall G) : HasTerminalOddHall D := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H.map e.toMonoidHom, (Subgroup.card_map_of_injective e.injective).trans (hH.trans (congrArg oddPart (Nat.card_congr e.toEquiv)))⟩

/-- The preimage of the odd Hall subgroup is solvable, and its own odd Hall subgroup has the required order. -/
theorem hasTerminalOddHall_of_solvable_kernel {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] (h : HasTerminalOddHall (G ⧸ N)) : HasTerminalOddHall G := by
  obtain ⟨H, hH⟩ := h
  let : Group.IsSolvable H := OddOrder.feitThompson (G := H) (hH.symm ▸ odd_oddPart Nat.card_pos.ne')
  let K := H.comap (QuotientGroup.mk' N)
  let : Group.IsSolvable K := isSolvable_comap_quotient_mk' N H
  have hi : K.index = H.index := H.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
  have hK : Nat.card K = Nat.card N * Nat.card H := by
    have hk := K.card_mul_index
    rw [hi] at hk
    have hn := N.card_mul_index
    rw [N.index_eq_card, ← H.card_mul_index, ← Nat.mul_assoc] at hn
    have hpos : 0 < H.index := by rw [H.index_eq_card]; exact Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hpos (hk.trans hn.symm)
  have ho : oddPart (Nat.card H) = Nat.card H := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    (Or.inr ((hH.symm ▸ odd_oddPart Nat.card_pos.ne').not_two_dvd_nat))
  have hodd : oddPart (Nat.card G) = oddPart (Nat.card N) * Nat.card H := by
    rw [← N.card_mul_index, N.index_eq_card, hH]
    exact Nat.ordCompl_mul _ _ 2
  obtain ⟨F, hF⟩ := exists_odd_hall_of_solvable (G := K)
  refine ⟨F.map K.subtype, (Subgroup.card_map_of_injective K.subtype_injective).trans (hF.trans ?_)⟩
  rw [hK, hodd]
  exact (Nat.ordCompl_mul _ _ 2).trans (congrArg (oddPart (Nat.card N) * ·) ho)

theorem hasOddHallInBinaryCore_of_terminal (G : FiniteGrp.{0})
    (h : HasTerminalOddHall (G ⧸ solvableRadical G)) :
    HasOddHallInBinaryCore (oddPart (Nat.card G)) G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 G := default
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  have hD := hasTerminalOddHall_of_equiv (quotientSolvableRadicalEquiv T.normalCore).symm h
  obtain ⟨F, hF⟩ := hasTerminalOddHall_of_solvable_kernel (solvableRadical (G ⧸ T.normalCore)) hD
  obtain ⟨u, _, hc, _⟩ := exists_card_sylow_core_quotient T (two_pow_mul_oddPart (Nat.card G)).symm
    (odd_oddPart Nat.card_pos.ne').not_two_dvd_nat
  refine ⟨T, F, hF.trans ?_⟩
  rw [hc, show oddPart (2 ^ u * oddPart (Nat.card G)) = oddPart (2 ^ u) * oddPart (oddPart (Nat.card G)) from Nat.ordCompl_mul _ _ 2,
    oddPart_two_pow, one_mul]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (odd_oddPart Nat.card_pos.ne').not_two_dvd_nat)

end Erdos1160
