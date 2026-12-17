module

public import Erdos1160.Order11700LineGeometry
public import Erdos1160.RegularSylowComplement
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.OrderOneThousandEightInvolutionIncidence
import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.SeedFourteen

theorem gWith_order11700_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 11700 = 0 := by
  classical
  have he : {G : FiniteGrp.{0} | Nat.card G = 11700 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 11700))
      rw [hG] at h
      omega
    obtain ⟨h26,hti⟩ := order11700_five_lines hG hns
    let U : Sylow 3 G := default
    have h9 := (sylow_card_index_of_card_eq_prime_pow_mul U (a := 2) (k := 1300) hG (by decide)).1
    let := Fintype.ofFinite (Sylow 5 G)
    let := Fintype.ofFinite U
    have hfix (a : U) (ha : a ≠ 1) : Fintype.card (fixedBy (Sylow 5 G) a) = 2 := by
      let F := fixedBy (Sylow 5 G) (a : G)
      have hp := U.isPGroup'.to_le (zpowers_le.mpr a.property)
      have hmod := hp.card_modEq_card_fixedPoints (Sylow 5 G)
      rw [fixedPoints_zpowers_eq_fixedBy,h26] at hmod
      change 26 % 3 = Nat.card F % 3 at hmod
      let : Nontrivial F := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u,v,hne⟩ := exists_pair_ne F
      have hne' : u.val ≠ v.val := fun h => hne (Subtype.ext h)
      have h25 := (sylow_card_index_of_card_eq_prime_pow_mul u.val (a := 2) (k := 468) hG (by decide)).1
      obtain ⟨c,hc,hcard⟩ := fixed_sylows_of_regular_complement u.val v.val hne'.symm (hti _ _ hne')
        (by rw [h26,h25]; decide) (mem_fixedBy.mp u.property) (mem_fixedBy.mp v.property)
      have hlt := order1040_simple_fixedBy_sylow_lt (p := 5) (show (a : G) ≠ 1 from fun h => ha (Subtype.ext h))
        (h26 ▸ (by decide : 1 < 26))
      rw [h26,hcard] at hlt
      rw [h25] at hc
      change Nat.card F = c + 1 at hcard
      rw [hcard] at hmod
      have ht : ∀ c ∈ (25 : ℕ).divisors, c + 1 < 26 → 26 % 3 = (c + 1) % 3 → c + 1 = 2 := by decide
      rw [Fintype.card_eq_nat_card]
      exact hcard.trans (ht _ (Nat.mem_divisors.mpr ⟨hc,by decide⟩) hlt hmod)
    have hone : Fintype.card (fixedBy (Sylow 5 G) (1 : U)) = 26 := by
      rw [Fintype.card_eq_nat_card,fixedBy_one_eq_univ,Nat.card_coe_set_eq,Set.ncard_univ,h26]
    have hcardU : Fintype.card U = 9 := (Nat.card_eq_fintype_card.symm.trans h9)
    have hsum := sum_card_fixedBy_eq_card_orbits_mul_card_group (G := U) (X := Sylow 5 G)
    rw [← Finset.sum_erase_add (Finset.univ : Finset U)
      (fun a => Fintype.card (fixedBy (Sylow 5 G) a)) (Finset.mem_univ (1 : U)),hone,hcardU] at hsum
    have hrest : ∑ a ∈ (Finset.univ : Finset U).erase 1, Fintype.card (fixedBy (Sylow 5 G) a) = 16 := by
      calc
        _ = ∑ a ∈ (Finset.univ : Finset U).erase 1, (2 : ℕ) :=
          Finset.sum_congr rfl (fun a ha => hfix a (Finset.mem_erase.mp ha).1)
        _ = 16 := by
          rw [Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ (1 : U)),Finset.card_univ,Fintype.card_eq_nat_card]
          change (Nat.card U - 1) • (2 : ℕ) = 16
          rw [h9]
          decide
    rw [hrest] at hsum
    omega
  simp [gWith,he]

end Erdos1160.SeedFourteen
