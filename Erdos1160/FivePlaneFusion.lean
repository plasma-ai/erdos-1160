module

public import Erdos1160.OddPlaneProjection
public import Erdos1160.SimpleAbelianSylowTransfer
import Mathlib.GroupTheory.Index

/-!
# Fusion when the Sylow five-subgroups intersect trivially

An element conjugating a nonidentity element back into the Sylow
subgroup normalizes it. If the normalizer has order 50, it acts by the
identity and inversion, with kernel of order 25.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative Classical

namespace Erdos1160.OddPlane

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

local instance fusionFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

set_option maxHeartbeats 1600000 in
theorem fusion_of_disjoint (P : Sylow 5 G) [Fintype P] [IsMulCommutative P]
    (hP : Nat.card P = 25) (hp : P.toSubgroup ≠ ⊤)
    (hN : Nat.card (normalizer (P : Set G)) = 50)
    (hti : ∀ (Q : Sylow 5 G) (x : G), x ≠ 1 → x ∈ P → x ∈ Q → P = Q) :
    Fusion P.toSubgroup.subtype := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := normalizer (P : Set G)
  let K := P.toSubgroup.subgroupOf N
  have hK : Nat.card K = 25 :=
    (Nat.card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv).trans hP
  have hi : K.index = 2 := by
    have h := K.card_mul_index
    rw [hK, hN] at h
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [hN]; decide)
  let t := u.val
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe u).trans hu
  have htP : t ∉ P := by
    intro h
    have hd := P.toSubgroup.orderOf_dvd_natCard h
    rw [ht, hP] at hd
    exact (by decide : ¬ 2 ∣ 25) hd
  have htt : t * t = 1 := by rw [← pow_two, ← ht, pow_orderOf_eq_one]
  intro x y hx
  have hx' : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
  have hne : (x : G) ≠ (x : G)⁻¹ := by
    intro h
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one
      (show (x : G) ^ 2 = 1 by rw [pow_two, ← eq_inv_iff_mul_eq_one]; exact h))
      (P.toSubgroup.orderOf_dvd_natCard x.property)
    rw [hP] at hd
    exact hx' (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd))
  have hinv : t * (x : G) * t⁻¹ = (x : G)⁻¹ :=
    sylow_abelian_normalizer_involution_inverts P hp (by rw [hP]; exact hN)
      u.property htP htt x.property
  have hact (g : G) (hg : g * (x : G) * g⁻¹ ∈ P) (hg' : g ∉ P) :
      g * (x : G) * g⁻¹ = (x : G)⁻¹ := by
    have hh : g * (x : G) * g⁻¹ ≠ 1 :=
      fun he => hx' ((MulAut.conj g).injective (he.trans (map_one _).symm))
    have hnorm : g ∈ N := Sylow.smul_eq_iff_mem_normalizer.mp
      (hti (g • P) _ hh hg (Subgroup.mem_map.mpr ⟨x, x.property, rfl⟩)).symm
    have hgt : (⟨g, hnorm⟩ : N) * u ∈ K :=
      (mul_mem_iff_of_index_two hi).mpr (iff_of_false hg' htP)
    have hc : Commute (g * t) ((x : G)⁻¹) := congrArg Subtype.val
      (mul_comm (⟨_, hgt⟩ : P) x⁻¹)
    calc
      _ = g * t * (t * (x : G) * t⁻¹) * (g * t)⁻¹ := by
        rw [← mul_assoc (g * t) (t * (x : G)), ← mul_assoc (g * t) t,
          mul_assoc g t t, htt, mul_one, mul_inv_rev, mul_assoc (g * (x : G)) t⁻¹, ← mul_assoc t⁻¹,
          ← mul_inv_rev, htt, inv_one, one_mul]
      _ = _ := by rw [hinv, hc.mul_inv_cancel]
  have hc : centralizer ({(x : G)} : Set G) = P.toSubgroup := by
    apply le_antisymm
    · intro g hg
      have he : g * (x : G) * g⁻¹ = (x : G) :=
        mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_singleton_iff.mp hg)
      by_contra hgp
      exact hne (he.symm.trans (hact g (he.symm ▸ x.property) hgp))
    · exact P.le_centralizer.trans (centralizer_le (Set.singleton_subset_iff.mpr x.property))
  have hf : IsConj (x : G) (y : G) ↔ x = y ∨ x = y⁻¹ := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := isConj_iff.mp h
      by_cases hgp : g ∈ P
      · have hcomm : Commute g (x : G) :=
          congrArg Subtype.val (mul_comm (⟨g, hgp⟩ : P) x)
        exact Or.inl (Subtype.ext (hcomm.mul_inv_cancel.symm.trans hg))
      · have h := hact g (hg.symm ▸ y.property) hgp
        exact Or.inr (inv_eq_iff_eq_inv.mp (Subtype.ext (h.symm.trans hg)))
    · rintro (rfl | h)
      · exact IsConj.refl _
      · exact isConj_iff.mpr ⟨t, hinv.trans (congrArg Subtype.val (inv_eq_iff_eq_inv.mpr h))⟩
  change (∑ χ : Irr G, χ (x : G) * starRingEnd ℂ (χ (y : G))) = _
  rw [Irr.second_orthogonality, hc, hP]
  simp only [hf]
  by_cases h : x = y
  · subst y
    have hx'' : x ≠ x⁻¹ := fun he => hne (congrArg Subtype.val he)
    simp [hx'']
  · simp [h]

end Erdos1160.OddPlane
