module

public import Erdos1160.SmallProperPrimeSquareSylow
public import Erdos1160.CrossSylowAction
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Subgroup

open scoped IsMulCommutative

namespace Erdos1160

/-- A common nonidentity element of two abelian Sylow subgroups places both in a
proper centralizer. Its Sylow count divides the ambient Sylow index. -/
theorem false_of_prime_square_local_indices {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p m k b : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ 2 * m) (hm : ¬ p ∣ m)
    (hns : ¬ Group.IsSolvable G) (hk : ¬ p ^ 2 * m ∣ k.factorial) (hb : p ^ 2 * m < b * (k + 1))
    (hlocal : ∀ r ∈ m.divisors, r ≡ 1 [MOD p] → p ^ 2 * r < b → r = 1)
    (hglobal : ∀ r ∈ m.divisors, r ≡ 1 [MOD p ^ 2] → r = 1) : False := by
  have hinfo (P : Sylow p G) : Nat.card P = p ^ 2 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P hG hm
  have hsmall := card_lt_of_factorial_index_bound (G := G) (k := k) (b := b)
    (hG.symm ▸ hk) (hG.symm ▸ hb)
  have hcen : center G = ⊥ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_right
    intro h
    let : IsMulCommutative G := center_eq_top_iff.mp h
    exact hns inferInstance
  let P : Sylow p G := default
  have ht {U V : Sylow p G} {x : G} (hx : x ≠ 1) (hu : x ∈ U) (hv : x ∈ V) : U = V := by
    let C := centralizer ({x} : Set G)
    have hproper : C ≠ ⊤ := by
      intro htop
      have h : x ∈ center G := mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp
        (show g ∈ C from htop ▸ mem_top _)
      exact hx (mem_bot.mp (hcen ▸ h))
    have hle (T : Sylow p G) (ht : x ∈ T) : T.toSubgroup ≤ C := by
      let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hinfo T).1
      exact fun y hy => mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (mul_comm (⟨y, hy⟩ : T) (⟨x, ht⟩ : T)))
    let R := U.subtype (hle U hu)
    have hR : Nat.card R = p ^ 2 := (Nat.card_congr (subgroupOfEquivOfLe (hle U hu)).toEquiv).trans (hinfo U).1
    have hindex : R.index ∣ m := (hinfo U).2 ▸ relIndex_dvd_index_of_le (hle U hu)
    have hdiv := R.card_dvd_index.trans hindex
    have hbound : p ^ 2 * Nat.card (Sylow p C) < b := by
      calc
        _ ≤ p ^ 2 * R.index := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero R.toSubgroup.index_ne_zero_of_finite) R.card_dvd_index)
        _ = Nat.card C := hR ▸ R.card_mul_index
        _ < b := hsmall C hproper
    have hm0 : m ≠ 0 := (hinfo U).2 ▸ U.toSubgroup.index_ne_zero_of_finite
    have hone := hlocal _ (Nat.mem_divisors.mpr ⟨hdiv, hm0⟩) (card_sylow_modEq_one p C) hbound
    let : Subsingleton (Sylow p C) := Finite.card_le_one_iff_subsingleton.mp hone.le
    exact Sylow.subtype_injective (Subsingleton.elim R (V.subtype (hle V hv)))
  have hc := card_sylow_modEq_one_of_trivial_intersections P (fun hx hu hv => ht hx hu hv)
  rw [(hinfo P).1] at hc
  have hpd : p ∣ Nat.card G := by rw [hG]; exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  obtain ⟨hd, hgt, _, _⟩ := cross_sylow_count P hpd hns (hinfo P).2
  exact (ne_of_gt hgt) (hglobal _ hd hc)

end Erdos1160
