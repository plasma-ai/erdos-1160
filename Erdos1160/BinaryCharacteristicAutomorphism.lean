module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.CharacteristicAutomorphismKernelRank
public import Erdos1160.FrattiniSylowThree
public import Erdos1160.PrimePowerSylowAutBound

/-!
# Sylow bounds from a characteristic binary subgroup
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]
variable (N : Subgroup G) [N.Characteristic]

private theorem card_range_sylow_restricted_characteristic_action_le
    {p C : ℕ} [Fact p.Prime] (S : Sylow p (MulAut G))
    (hC : ∀ A : Sylow p (MulAut N), Nat.card A ≤ C) :
    Nat.card ((characteristicSubgroupQuotientMulAut N).domRestrict S.toSubgroup).range ≤
      C * Nat.card (MulAut (G ⧸ N)) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (MulAut (G ⧸ N)) :=
    Finite.of_injective (fun a : MulAut (G ⧸ N) => (a : (G ⧸ N) → G ⧸ N)) DFunLike.coe_injective
  let f := (characteristicSubgroupQuotientMulAut N).domRestrict S.toSubgroup
  let fN := (MonoidHom.fst (MulAut N) (MulAut (G ⧸ N))).comp f
  have hp : IsPGroup p fN.range := S.isPGroup'.of_surjective fN.rangeRestrict
    fN.rangeRestrict_surjective
  obtain ⟨A, hA⟩ := hp.exists_le_sylow
  let encode (x : f.range) : A × MulAut (G ⧸ N) :=
    (⟨x.val.1, hA (by
      obtain ⟨y, hy⟩ := x.property
      exact ⟨y, congrArg Prod.fst hy⟩)⟩, x.val.2)
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : A × MulAut (G ⧸ N) => z.1.val) hab)
      (congrArg (fun z : A × MulAut (G ⧸ N) => z.2) hab)
  calc
    Nat.card f.range ≤ Nat.card (A × MulAut (G ⧸ N)) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card A * Nat.card (MulAut (G ⧸ N)) := Nat.card_prod _ _
    _ ≤ C * Nat.card (MulAut (G ⧸ N)) := Nat.mul_le_mul_right _ (hC A)

private theorem card_sylow_odd_mulAut_le_of_characteristic_binary_action_bound
    {p r C : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r)
    (S : Sylow p (MulAut G)) (hC : ∀ A : Sylow p (MulAut N), Nat.card A ≤ C) :
    Nat.card S ≤ C * Nat.card (MulAut (G ⧸ N)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := characteristicSubgroupQuotientMulAut N
  let g := f.domRestrict S.toSubgroup
  have hker := isPGroup_ker_characteristicSubgroupQuotientMulAut N (IsPGroup.of_card hN)
  have hkerBot : g.ker = ⊥ := by
    rw [MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact IsPGroup.disjoint_of_ne 2 p (Ne.symm hp2) _ _ hker S.isPGroup'
  have hcard := Subgroup.card_ker_mul_card_range g
  rw [hkerBot, Subgroup.card_bot, one_mul] at hcard
  exact hcard.ge.trans (card_range_sylow_restricted_characteristic_action_le N S hC)

/-- An odd Sylow subgroup of the automorphism group is controlled by its
restrictions to the characteristic binary subgroup and the quotient. -/
theorem card_sylow_odd_mulAut_le_of_characteristic_binary
    {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r)
    (S : Sylow p (MulAut G)) : Nat.card S ≤ 4 ^ r * Nat.card (MulAut (G ⧸ N)) :=
  card_sylow_odd_mulAut_le_of_characteristic_binary_action_bound N hp2 hN S
    (card_sylow_odd_prime_mulAut_le_four_pow hp2 hN)

/-- Use the sharper bound for three on the binary subgroup. -/
theorem card_sylow_three_mulAut_le_of_characteristic_binary
    {r : ℕ} (hN : Nat.card N = 2 ^ r) (S : Sylow 3 (MulAut G)) :
    Nat.card S ≤ 3 ^ r * Nat.card (MulAut (G ⧸ N)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact card_sylow_odd_mulAut_le_of_characteristic_binary_action_bound N (by decide) hN S
    (card_sylow_three_mulAut_le_three_pow hN)

/-- A binary Sylow subgroup of the automorphism group is bounded by its two
actions and by the displacements of lifts of quotient generators. -/
theorem card_sylow_two_mulAut_le_of_characteristic_binary
    {r : ℕ} (hN : Nat.card N = 2 ^ r) (S : Sylow 2 (MulAut G)) :
    Nat.card S ≤ 2 ^ (r.choose 2 + r * Group.rank (G ⧸ N)) * Nat.card (MulAut (G ⧸ N)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := characteristicSubgroupQuotientMulAut N
  let g := f.domRestrict S.toSubgroup
  have hker : Nat.card g.ker ≤ 2 ^ (r * Group.rank (G ⧸ N)) := by
    rw [MonoidHom.ker_domRestrict]
    let i : f.ker.subgroupOf S.toSubgroup → f.ker := fun a => ⟨a.val.val, a.property⟩
    have hi : Function.Injective i := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : f.ker => x.val) h))
    calc
      _ ≤ Nat.card f.ker := Nat.card_le_card_of_injective i hi
      _ ≤ Nat.card N ^ Group.rank (G ⧸ N) :=
        card_ker_characteristicSubgroupQuotientMulAut_le_pow_rank N
      _ = 2 ^ (r * Group.rank (G ⧸ N)) := by rw [hN, pow_mul]
  have hRange := card_range_sylow_restricted_characteristic_action_le N S
    (card_sylow_mulAut_prime_pow_le_choose_two hN)
  calc
    Nat.card S = Nat.card g.ker * Nat.card g.range := (Subgroup.card_ker_mul_card_range g).symm
    _ ≤ 2 ^ (r * Group.rank (G ⧸ N)) * (2 ^ r.choose 2 * Nat.card (MulAut (G ⧸ N))) :=
      Nat.mul_le_mul hker hRange
    _ = _ := by rw [← mul_assoc, ← pow_add, add_comm]

end Erdos1160

/-- info: 'Erdos1160.card_sylow_three_mulAut_le_of_characteristic_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_mulAut_le_of_characteristic_binary

/-- info: 'Erdos1160.card_sylow_two_mulAut_le_of_characteristic_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_le_of_characteristic_binary
