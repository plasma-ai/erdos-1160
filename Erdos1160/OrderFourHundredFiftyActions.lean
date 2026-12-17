module

public import Erdos1160.SplitActionCount
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SylowCore

/-!
# Action counts for a kernel of order twenty-five and complement of order eighteen

One Sylow subgroup of the complement has prime-power action. Conjugation
normalizes this part of the action without changing the semidirect product.
Restrictions to the two Sylow subgroups determine the full action.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- If two subgroups generate the complement, their two restrictions determine
the action. For a prime-power first subgroup, it suffices to count actions
whose first restriction lands in a fixed Sylow automorphism subgroup. -/
theorem gWith_split_le_of_sylow_restricted_action_hom_count
    (N Q : FiniteGrp.{0}) (n : ℕ) (P R : Subgroup Q)
    (hgen : Subgroup.closure ((P : Set Q) ∪ (R : Set Q)) = ⊤)
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (S : Sylow p (MulAut N)) :
    gWith (HasSplitPresentation N Q) n ≤
      Nat.card (P →* S) * Nat.card (R →* MulAut N) := by
  classical
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (Q →* MulAut N) := Finite.of_injective
    (fun φ : Q →* MulAut N => (φ : Q → MulAut N)) DFunLike.coe_injective
  let : Finite (P →* S) := Finite.of_injective
    (fun φ : P →* S => (φ : P → S)) DFunLike.coe_injective
  let : Finite (R →* MulAut N) := Finite.of_injective
    (fun φ : R →* MulAut N => (φ : R → MulAut N)) DFunLike.coe_injective
  let A := {φ : Q →* MulAut N // P.map φ ≤ (S : Subgroup (MulAut N))}
  let key (φ : A) : (P →* S) × (R →* MulAut N) :=
    ((φ.val.comp P.subtype).codRestrict (S : Subgroup (MulAut N))
      (fun x => φ.property (Subgroup.mem_map_of_mem φ.val x.property)),
      φ.val.comp R.subtype)
  have hinj : Function.Injective key := by
    intro φ ψ h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) ⟨x, hx⟩)
    · exact DFunLike.congr_fun (congrArg Prod.snd h) ⟨x, hx⟩
  apply gWith_split_le_of_representatives
  refine ⟨A, inferInstance, Subtype.val, ?_, ?_⟩
  · simpa only [Nat.card_prod] using Nat.card_le_card_of_injective key hinj
  · intro φ
    obtain ⟨T, hT⟩ := (hP.map φ).exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut N) T S
    have hmap := congrArg (fun U : Sylow p (MulAut N) => (U : Subgroup (MulAut N))) ha
    rw [Sylow.coe_subgroup_smul] at hmap
    let ψ := (MulAut.conj a).toMonoidHom.comp φ
    have hψ : P.map ψ ≤ S := by
      change P.map ((MulAut.conj a).toMonoidHom.comp φ) ≤ S
      rw [← Subgroup.map_map]
      change (T : Subgroup (MulAut N)).map (MulAut.conj a).toMonoidHom = S at hmap
      exact hmap ▸ Subgroup.map_mono hT
    exact ⟨⟨ψ, hψ⟩, ⟨SemidirectProduct.congr' a (MulEquiv.refl Q)⟩⟩

/-- Generating ranks give a uniform bound for the two restrictions. -/
theorem gWith_split_le_of_sylow_restricted_action
    (N Q : FiniteGrp.{0}) (n : ℕ) (P R : Subgroup Q)
    (hgen : Subgroup.closure ((P : Set Q) ∪ (R : Set Q)) = ⊤)
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (S : Sylow p (MulAut N)) :
    gWith (HasSplitPresentation N Q) n ≤
      Nat.card S ^ Group.rank P * Nat.card (MulAut N) ^ Group.rank R := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  exact (gWith_split_le_of_sylow_restricted_action_hom_count N Q n P R hgen hP S).trans
    (Nat.mul_le_mul card_monoidHom_le_card_pow_rank card_monoidHom_le_card_pow_rank)

/-- At most 4320 action representatives are needed for each kernel of order
twenty-five and complement of order eighteen. -/
theorem gWith_order_four_hundred_fifty_fixed_split_le
    (N Q : FiniteGrp.{0}) (hN : Nat.card N = 25) (hQ : Nat.card Q = 18) :
    gWith (HasSplitPresentation N Q) 450 ≤ 4320 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 Q := default
  let R : Sylow 2 Q := default
  have hP : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 2) hQ (by decide)).1
  have hR : Nat.card R = 2 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 9) hQ (by decide)).1
  let K := Subgroup.closure ((P : Set Q) ∪ (R : Set Q))
  have hPK : (P : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have hRK : (R : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inr hx)
  have h9 : 9 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le hPK
  have h2 : 2 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le hRK
  have h18 : 18 ∣ Nat.card K := Nat.lcm_dvd h9 h2
  have hKcard : Nat.card K = Nat.card Q := by
    apply Nat.le_antisymm (Nat.card_le_card_of_injective K.subtype K.subtype_injective)
    rw [hQ]
    exact Nat.le_of_dvd Nat.card_pos h18
  have hgen : K = ⊤ := K.eq_top_of_card_eq hKcard
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 3 (MulAut N) := default
  have hS := card_sylow_three_mulAut_twenty_five_le hN S
  have hAut : Nat.card (MulAut N) ≤ 480 :=
    Nat.le_of_dvd (by decide : 0 < 480) (card_mulAut_prime_square_dvd Nat.prime_five hN)
  have hPrank := rank_le_two_of_card_prime_sq Nat.prime_three hP
  have hRrank := rank_le_of_card_two_pow R (a := 1) hR
  calc
    _ ≤ Nat.card S ^ Group.rank P * Nat.card (MulAut N) ^ Group.rank R :=
      gWith_split_le_of_sylow_restricted_action N Q 450 P R hgen P.isPGroup' S
    _ ≤ 3 ^ 2 * 480 ^ 1 := Nat.mul_le_mul
      ((Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by decide) hPrank))
      ((Nat.pow_le_pow_left hAut _).trans (Nat.pow_le_pow_right (by decide) hRrank))
    _ = 4320 := by decide

/--
info: 'Erdos1160.gWith_split_le_of_sylow_restricted_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_split_le_of_sylow_restricted_action

/--
info: 'Erdos1160.gWith_order_four_hundred_fifty_fixed_split_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order_four_hundred_fifty_fixed_split_le

end Erdos1160
