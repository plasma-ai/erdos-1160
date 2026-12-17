module

public import Erdos1160.Order1560ProperDivisors
public import Mathlib.GroupTheory.Subgroup.Simple

import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.SelfCentralizingOddHall
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order 1560 with trivial solvable radical

A proper nonsolvable normal subgroup has order 60, 120, or 780. The
order-780 case supplies a characteristic Sylow thirteen subgroup. In
the other cases conjugation is faithful but the automorphism group has
order prime to thirteen.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160

variable {G : Type} [Group G] [Finite G]

private theorem false_of_radical_free_order1560_normal_sixty_or_one_twenty
    (hG : Nat.card G = 1560)
    (hrad : ∀ T : Subgroup G, T.Normal → Group.IsSolvable T → T = ⊥)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 60 ∨ Nat.card N = 120) : False := by
  let Z := center N
  let Z' := Z.map N.subtype
  let eZ := Z.equivMapOfInjective N.subtype N.subtype_injective
  have hZsolv : Group.IsSolvable Z' := Group.isSolvable_of_surjective
    (f := eZ.toMonoidHom) eZ.surjective
  have hZ'b := hrad Z' inferInstance hZsolv
  have hZ : Z = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hx' : (x : G) ∈ Z' := ⟨x, hx, rfl⟩
    rw [hZ'b, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (Subtype.ext hx')
  let f : G →* MulAut N := MulAut.conjNormal
  let C := f.ker
  have hC : C = centralizer (N : Set G) := conjNormal_ker_eq_centralizer N
  let q := (QuotientGroup.mk' N).domRestrict C
  have hq : Function.Injective q := by
    apply q.ker_eq_bot_iff.mp
    refine le_antisymm ?_ bot_le
    intro x hx
    have hxq : (QuotientGroup.mk' N) (x : G) = 1 := MonoidHom.mem_ker.mp hx
    let y : N := ⟨x, (QuotientGroup.eq_one_iff (x : G)).mp hxq⟩
    have hxC : (x : G) ∈ centralizer (N : Set G) := hC ▸ x.property
    have hy : y ∈ Z := by
      apply Subgroup.mem_center_iff.mpr
      intro z
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC z z.property)
    rw [hZ, Subgroup.mem_bot] at hy
    exact Subgroup.mem_bot.mpr (Subtype.ext (congrArg (fun z : N => (z : G)) hy))
  have hQ : Nat.card (G ⧸ N) = 26 ∨ Nat.card (G ⧸ N) = 13 := by
    have h := N.card_mul_index
    rw [N.index_eq_card, hG] at h
    rcases hN with hN | hN <;> rw [hN] at h <;> omega
  let : Group.IsSolvable (G ⧸ N) := isSolvable_of_primeFactors_card_le_two
    (FiniteGrp.of (G ⧸ N)) (by
      change (Nat.card (G ⧸ N)).primeFactors.card ≤ 2
      rcases hQ with h | h <;> rw [h] <;> decide +kernel)
  have hCs : Group.IsSolvable C := Group.isSolvable_of_isSolvable_injective hq
  have hf : Function.Injective f := f.ker_eq_bot_iff.mp (hrad C inferInstance hCs)
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  let P : Sylow 13 (MulAut N) := default
  have hcop : ¬ 13 ∣ Nat.card N := by rcases hN with h | h <;> rw [h] <;> decide
  have hP : Nat.card P ≤ 1 := by
    apply (card_sylow_mulAut_le_prod_linear_of_not_dvd_card hcop P).trans
    rcases hN with h | h <;> rw [h] <;> decide +kernel
  have hd : 13 ∣ Nat.card (MulAut N) := by
    exact (show 13 ∣ Nat.card G from hG.symm ▸ (by decide : 13 ∣ 1560)).trans
      (Subgroup.card_dvd_of_injective f hf)
  exact (by decide : ¬ 13 ≤ 1) ((Nat.le_of_dvd Nat.card_pos (P.dvd_card_of_dvd_card hd)).trans hP)

/-- A group of order 1560 with trivial solvable radical is simple. -/
theorem order1560_isSimpleGroup_of_radical_free (hG : Nat.card G = 1560)
    (hrad : ∀ T : Subgroup G, T.Normal → Group.IsSolvable T → T = ⊥) : IsSimpleGroup G := by
  classical
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  constructor
  intro N hN
  let : N.Normal := hN
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  by_cases htop : N = ⊤
  · exact Or.inr htop
  exfalso
  have hlt : Nat.card N < 1560 :=
    (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr htop)).trans_eq (Subgroup.card_top.trans hG)
  have hn : ¬ Group.IsSolvable N := fun h => hbot (hrad N hN h)
  have hcases := card_eq_sixty_or_one_twenty_or_seven_eighty_of_nonsolvable_proper_dvd_1560
    (hG ▸ N.card_subgroup_dvd_card) hlt hn
  rcases hcases with h | h | h
  · exact false_of_radical_free_order1560_normal_sixty_or_one_twenty hG hrad N (Or.inl h)
  · exact false_of_radical_free_order1560_normal_sixty_or_one_twenty hG hrad N (Or.inr h)
  · obtain ⟨T, hT, hsize⟩ := exists_normal_thirteen_of_card_order780 h
    let : Fact (Nat.Prime 13) := ⟨by decide⟩
    let P : Sylow 13 N := Sylow.ofCard T (by rw [hsize, h]; decide +kernel)
    let : T.Characteristic := P.characteristic_of_normal hT
    let R := T.map N.subtype
    have hR : Nat.card R = 13 := (Subgroup.card_map_of_injective N.subtype_injective).trans hsize
    let : Group.IsNilpotent R := (IsPGroup.of_card (p := 13) (n := 1) hR).isNilpotent
    rw [hrad R inferInstance inferInstance, Subgroup.card_bot] at hR
    contradiction

/-- A radical-free group of order 1560 has forty Sylow thirteen subgroups,
and each stabilizer acts nontrivially on its Sylow subgroup. -/
theorem order1560_radical_free_sylow_thirteen (hG : Nat.card G = 1560)
    (hrad : ∀ T : Subgroup G, T.Normal → Group.IsSolvable T → T = ⊥)
    [Fact (Nat.Prime 13)] (P : Sylow 13 G) :
    IsSimpleGroup G ∧ Nat.card (Sylow 13 G) = 40 ∧
      Nat.card (normalizer (P : Set G)) = 39 ∧
      ¬ normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  let : IsSimpleGroup G := order1560_isSimpleGroup_of_radical_free hG hrad
  have hp : Nat.card P = 13 ∧ P.index = 120 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 120) hG (by decide)
  have hd : Nat.card (Sylow 13 G) ∣ 120 := hp.2 ▸ P.card_dvd_index
  have hcases : ∀ d ∈ (120 : ℕ).divisors, d ≡ 1 [MOD 13] → d = 1 ∨ d = 40 := by
    decide +kernel
  have h40 : Nat.card (Sylow 13 G) = 40 := by
    refine (hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 13 G)).resolve_left ?_
    intro h
    let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hb := hrad (P : Subgroup G) P.normal_of_subsingleton inferInstance
    have hc := hp.1
    rw [hb, Subgroup.card_bot] at hc
    contradiction
  have hM : Nat.card (normalizer (P : Set G)) = 39 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, h40, hG] at h
    omega
  refine ⟨inferInstance, h40, hM, ?_⟩
  intro hcentral
  let : IsCyclic P := isCyclic_of_prime_card hp.1
  let K := (MonoidHom.transferSylow P hcentral).ker
  have hK : Nat.card K = 120 :=
    (MonoidHom.ker_transferSylow_isComplement' P hcentral).index_eq_card.symm.trans hp.2
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h | h
  · rw [h, Subgroup.card_bot] at hK
    contradiction
  · rw [h, Subgroup.card_top, hG] at hK
    contradiction

end Erdos1160

/-- info: 'Erdos1160.order1560_isSimpleGroup_of_radical_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1560_isSimpleGroup_of_radical_free

/-- info: 'Erdos1160.order1560_radical_free_sylow_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1560_radical_free_sylow_thirteen
