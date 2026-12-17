module

public import Erdos1160.Order3584DihedralStructure
public import Erdos1160.RestrictedKernelCount
public import Erdos1160.SevenOrbitGenerators

import Erdos1160.OrderTwoFiftySixHighRank
import all Erdos1160.Order1792DihedralCount
import all Erdos1160.Order768NormalSylowBudget
import all Erdos1160.PrimeDihedralExtensionCount

/-!
# Dihedral extensions of order 3584 with kernel rank six or seven

The Frattini quotient of the binary kernel has order dividing 128.
Three rotation orbits suffice to generate the kernel, so three values
determine the inverting reflection action.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

local instance order3584CountPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Three seven-element orbits determine the reflection action for kernels of rank at most seven. -/
theorem gWith_seven_dihedral_kernel_le_of_rank_le_seven
    (N : FiniteGrp.{0}) {a B : ℕ} (hN : Nat.card N = 2 ^ a) (hrank : Group.rank N ≤ 7)
    (R : Sylow 7 (MulAut N)) (hR : Nat.card R ≤ B) :
    gWith (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) (2 ^ a * 14)
      ≤ B * (2 ^ a) ^ 3 * 2 ^ a := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let X := classesWith
    (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) (2 ^ a * 14)
  let U (f : MulAut N) (u : Fin 3 → N) : Prop :=
    Subgroup.closure (Set.range (fun i : Fin 7 × Fin 3 =>
      (f ^ (i.1 : ℕ)) (u i.2))) = ⊤
  let A := {f : R // ∃ u : Fin 3 → N, U (f : MulAut N) u}
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E (DihedralGroup 7))
      (d : S.DihedralPrimeLifts) (a : A), (a.val : MulAut N) = S.conjAct d.rotation ∧
        cls E = x.val := by
    obtain ⟨E, ⟨_, h7, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨T, d, hd⟩ := exists_prime_dihedral_lifts_in_sylow (p := 7) (r := a)
      (by decide) hN S R
    let f := T.conjAct d.rotation
    let s := T.conjAct d.reflection
    obtain ⟨hτ, hστ⟩ := seven_dihedral_frattini_action T d
      (order1792_rotation_action_ne_one T d h7) (IsPGroup.of_card hN)
    let hpg := IsPGroup.of_card (p := 2) (n := a) hN
    obtain ⟨c⟩ := frattini_binary_coordinates hpg
    let V := N ⧸ frattini N
    let : IsMulCommutative V := ⟨⟨fun z v => c.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have hsq (x : V) : x ^ 2 = 1 := by
      apply c.injective
      rw [map_pow, map_one]
      apply Multiplicative.toAdd.injective
      funext i
      change ((2 : ℕ) • Multiplicative.toAdd (c x)) i = 0
      rw [two_nsmul]
      exact CharTwo.add_self_eq_zero _
    have hV : Nat.card V ∣ 128 := by
      change Nat.card (N ⧸ frattini N) ∣ 2 ^ 7
      rw [card_frattini_quotient_two_pow_rank hpg]
      exact pow_dvd_pow 2 hrank
    obtain ⟨_, w, hw⟩ := seven_orbit_generators_of_inversion hV hsq hτ hστ
    exact ⟨E, T, d, ⟨⟨f, hd⟩, exists_orbit_generating_lifts f w hw⟩, rfl, hE⟩
  choose E S d v hv using hrep
  let u (v : A) := v.property.choose
  let code (x : X) : A × (Fin 3 → N) × N :=
    (v x, fun i => (S x).conjAct (d x).reflection (u (v x) i), (d x).square)
  have hinj : Function.Injective code := by
    intro x y he
    have ha' : v x = v y := congrArg Prod.fst he
    have hr : (S x).conjAct (d x).rotation = (S y).conjAct (d y).rotation := by
      rw [← (hv x).1, ← (hv y).1, ha']
    have hs (z : X) :
        MulAut.conj ((S z).conjAct (d z).reflection) ((S z).conjAct (d z).rotation) =
          ((S z).conjAct (d z).rotation)⁻¹ := by
      rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, (d z).conjugation, map_inv]
    have hσ : (S x).conjAct (d x).reflection = (S y).conjAct (d y).reflection := by
      have hgen : U ((v x).val : MulAut N) (u (v x)) := (v x).property.choose_spec
      have hxy := congrArg (fun v : A × (Fin 3 → N) × N => v.2.1) he
      change (fun i => (S x).conjAct (d x).reflection (u (v x) i)) =
        (fun i => (S y).conjAct (d y).reflection (u (v y) i)) at hxy
      rw [← ha'] at hxy
      apply inverters_eq_of_orbit_generators (hs x) (hr.symm ▸ hs y) (u (v x))
      · rwa [← (hv x).1]
      · exact congrFun hxy
    have h := (d x).mulEquiv_of_same_data (d y) hr hσ (congrArg (fun v => v.2.2) he)
    exact Subtype.ext ((hv x).2.symm.trans (((cls_eq_iff _ _).2 h).trans (hv y).2))
  have hA : Nat.card A ≤ B := (Nat.card_le_card_of_injective Subtype.val
    Subtype.val_injective).trans hR
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (A × (Fin 3 → N) × N) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card A * ((2 ^ a) ^ 3 * 2 ^ a) := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, hN]
    _ ≤ B * (2 ^ a) ^ 3 * 2 ^ a := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hA

private theorem gWith_order3584_dihedral_fixed_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 256) (hrank : Group.rank N ≤ 7) :
    gWith (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) 3584
      ≤ 49 * 256 ^ 3 * 256 := by
  let R : Sylow 7 (MulAut N) := default
  exact gWith_seven_dihedral_kernel_le_of_rank_le_seven N (a := 8) hN hrank R
    (card_sylow_seven_mulAut_le_forty_nine (a := 8) hN (by decide) R)

private theorem gWith_order256_rank_six_seven_le :
    gWith (fun N : FiniteGrp.{0} => 6 ≤ Group.rank N ∧ Group.rank N ≤ 7) 256 ≤ 19341198 := by
  let A := classesWith (fun N : FiniteGrp.{0} => Group.rank N = 6) 256
  let B := classesWith (fun N : FiniteGrp.{0} => Group.rank N = 7) 256
  have hcov : classesWith (fun N : FiniteGrp.{0} => 6 ≤ Group.rank N ∧ Group.rank N ≤ 7) 256 ⊆
      A ∪ B := by
    rintro _ ⟨N, ⟨hN, hlo, hhi⟩, rfl⟩
    have h : Group.rank N = 6 ∨ Group.rank N = 7 := by omega
    rcases h with h | h
    · exact Or.inl ⟨N, ⟨hN, h⟩, rfl⟩
    · exact Or.inr ⟨N, ⟨hN, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcov
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ _ := Nat.add_le_add order256_rank_six_le g_two_fifty_six_rank_seven_le_five_hundred_twelve

/-- The mixed dihedral families with binary kernel rank six or seven. -/
theorem gWith_order3584_dihedral_rank_six_seven_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
      (6 ≤ Group.rank N ∧ Group.rank N ≤ 7) ∧
      (¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7)))) 3584 ≤
      4070420830897569792 := by
  let Q (N : FiniteGrp.{0}) := 6 ≤ Group.rank N ∧ Group.rank N ≤ 7
  let P (N E : FiniteGrp.{0}) :=
    ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))
  have hcount : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Q N ∧ P N E) 3584 ≤
      gWith Q 256 * (49 * 256 ^ 3 * 256) := by
    apply gWith_by_restricted_kernel_le Q P
    · rintro N N' E e ⟨h7, ⟨S⟩⟩
      exact ⟨h7, ⟨changeKernel e S⟩⟩
    · intro N hN hr
      exact gWith_order3584_dihedral_fixed_kernel_le N hN hr.2
  exact hcount.trans ((Nat.mul_le_mul_right _ gWith_order256_rank_six_seven_le).trans_eq
    (by decide +kernel))

end Erdos1160

/--
info: 'Erdos1160.gWith_order3584_dihedral_rank_six_seven_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3584_dihedral_rank_six_seven_le
