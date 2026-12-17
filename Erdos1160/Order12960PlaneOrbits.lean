module

public import Erdos1160.Order12960InvariantSubgroups
public import Erdos1160.Order12960KernelSubgroupCounts
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.IndexNormal

/-! # At most four plane orbits for the alternating action -/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order12960

local notation "A" => alternatingGroup (Fin 4)

theorem alternating_four_index_ne_two (J : Subgroup A) : J.index ≠ 2 := by
  intro he
  let : J.Normal := normal_of_index_eq_two he
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : IsCyclic (A ⧸ J) := isCyclic_of_prime_card (J.index_eq_card.symm.trans he)
  have h := Abelianization.commutator_subset_ker (QuotientGroup.mk' J)
  rw [QuotientGroup.ker_mk', ← alternatingGroup.kleinFour_eq_commutator (by simp)] at h
  have h4 := card_dvd_of_le h
  rw [alternatingGroup.kleinFour_card_of_card_eq_four (by simp)] at h4
  have hh := J.card_mul_index
  rw [he, alternatingGroup.card_of_card_eq_four (by simp)] at hh
  omega

abbrev KernelPlane (N : Type*) [Group N] := {W : Subgroup N // Nat.card W = 9}

@[instance_reducible] noncomputable def planeAction {N : Type*} [Group N] (ρ : A →* MulAut N) : MulAction A (KernelPlane N) where
  smul a W := ⟨W.val.map (ρ a).toMonoidHom, (card_map_of_injective (ρ a).injective).trans W.property⟩
  one_smul W := by
    apply Subtype.ext
    change W.val.map (ρ 1).toMonoidHom = W.val
    rw [map_one]
    exact Subgroup.map_id W.val
  mul_smul a b W := by
    apply Subtype.ext
    change W.val.map (ρ (a*b)).toMonoidHom = (W.val.map (ρ b).toMonoidHom).map (ρ a).toMonoidHom
    rw [map_map, map_mul]
    rfl

def PlaneOrbit {N : Type*} [Group N] (ρ : A →* MulAut N) :=
  letI := planeAction ρ
  orbitRel.Quotient A (KernelPlane N)

theorem card_plane_orbits_le {N : Type} [CommGroup N] [Finite N] (hn : Nat.card N = 27)
    (hcube : ∀ x : N, x^3 = 1) (ρ : A →* MulAut N) (hf : kleinFourFixedSubgroup ρ = ⊥) :
    Nat.card (PlaneOrbit ρ) ≤ 4 := by
  classical
  let :=  planeAction ρ
  let X := KernelPlane N
  let Ω := orbitRel.Quotient A X
  let : Fintype Ω := Fintype.ofFinite _
  have hmin (W : X) : 3 ≤ Nat.card (orbit A W) := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer A W), ← index_eq_card]
    let J := stabilizer A W
    have hpos : 0 < J.index := Nat.pos_of_ne_zero J.index_ne_zero_of_finite
    have htwo := alternating_four_index_ne_two J
    have hone : J.index ≠ 1 := by
      intro h
      have ht : J = ⊤ := index_eq_one.mp h
      have hall (a : A) : W.val.map (ρ a).toMonoidHom = W.val := by
        have hm : a ∈ J := ht ▸ mem_top a
        exact congrArg Subtype.val (show a • W = W from hm)
      have hh := no_small_invariant_subgroup ρ hf W.val (by rw [W.property]) hall
      have hw := W.property
      rw [hh, card_bot] at hw
      contradiction
    change 3 ≤ J.index
    omega
  have hcard := Nat.card_congr (selfEquivSigmaOrbits A X)
  rw [Nat.card_sigma] at hcard
  have hl := Finset.sum_le_sum (fun o (_ : o ∈ (Finset.univ : Finset Ω)) => hmin o.out)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, Nat.cast_id, ← hcard] at hl
  have hx : Nat.card X ≤ 13 := (card_lines_and_planes hn hcube).2
  change Nat.card Ω ≤ 4
  omega

end Erdos1160.Order12960
