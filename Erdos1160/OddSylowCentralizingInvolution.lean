module

public import Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1980Simple
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- In a nonsolvable simple group of even order, an odd-sized Sylow orbit
of prime-order subgroups has a member centralized by an involution. -/
theorem exists_centralizing_involution_of_odd_prime_sylow_count
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ} [Fact p.Prime]
    (hns : ¬ Group.IsSolvable G) (h2 : 2 ∣ Nat.card G)
    (hP : ∀ P : Sylow p G, Nat.card P = p) (ho : ¬2 ∣ Nat.card (Sylow p G)) :
    ∃ (P : Sylow p G) (t : G), orderOf t = 2 ∧ t ∈ centralizer (P : Set G) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 G := default
  obtain ⟨P,hfix⟩ := T.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p G) ho
  have hTN : T.toSubgroup ≤ normalizer (P : Set G) := by
    intro t ht
    exact Sylow.smul_eq_iff_mem_normalizer.mp (hfix (⟨t,ht⟩ : T))
  let : IsCyclic P := isCyclic_of_prime_card (hP P)
  let : IsCyclic (MulAut P) := (IsCyclic.mulAutMulEquiv P).isCyclic.mpr
    (by rw [hP]; exact ZMod.isCyclic_units_prime (Fact.out : p.Prime))
  let f := P.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion hTN)
  have hker : Nat.card f.ker ≠ 1 := by
    intro h
    have hi : Function.Injective f := f.ker_eq_bot_iff.mp (f.ker.eq_bot_of_card_eq h)
    have hcy := isCyclic_of_injective f hi
    have hc := hcy.normalizer_le_centralizer ((Nat.minFac_eq_two_iff _).mpr h2)
    have hd : 2 ∣ Nat.card T := by
      simpa using T.pow_dvd_card_of_pow_dvd_card (n := 1) (by simpa using h2)
    have hl := Nat.le_of_dvd (Nat.card_pos (α := T)) hd
    exact noncentral_sylow_normalizer_of_simple T hl
      (T.toSubgroup.one_lt_index_of_ne_top (sylow_ne_top_of_not_solvable hns T)) hc
  have hd := (T.isPGroup'.to_subgroup f.ker).card_eq_or_dvd.resolve_left hker
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' (G := f.ker) 2 hd
  have hc : Subgroup.inclusion hTN w.val ∈ P.toSubgroup.normalizerMonoidHom.ker := w.property
  rw [Subgroup.normalizerMonoidHom_ker] at hc
  exact ⟨P,(w.val : G), (Subgroup.orderOf_coe w.val).trans ((Subgroup.orderOf_coe w).trans hw),hc⟩

/-- A centralizing involution fixes one modulo p Sylows. Its permutation sign
also forces the fixed count to equal the degree modulo four. -/
theorem false_of_odd_prime_sylow_fixed_test {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p r : ℕ} [Fact p.Prime] (hns : ¬ Group.IsSolvable G) (h2 : 2 ∣ Nat.card G)
    (hn : 2 < Nat.card G) (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hr : Nat.card (Sylow p G) = r) (hgt : 1 < r) (ho : ¬2 ∣ r)
    (htest : ∀ m ∈ Finset.range r, m ≡ 1 [MOD p] → ¬m ≡ r [MOD 4]) : False := by
  obtain ⟨P,t,ht,hc⟩ := exists_centralizing_involution_of_odd_prime_sylow_count hns h2 hP (hr ▸ ho)
  have htne : t ≠ 1 := by rintro rfl; simp at ht
  have hlt := order1040_simple_fixedBy_sylow_lt (p := p) htne (hr ▸ hgt)
  have hmod := card_fixedBy_sylow_modEq_one_of_centralizes P (hP P) hc
  classical
  let : Fintype (Sylow p G) := Fintype.ofFinite _
  let f := MulAction.toPermHom G (Sylow p G)
  have hs := sign_eq_one_of_simple_of_two_lt_card hn f t
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hm := card_fixedPoints_modEq_four_of_sign_eq_one (f t) (by rw [← map_pow,ht2,map_one]) hs
  have heven : Nat.card (fixedBy (Sylow p G) t) ≡ Nat.card (Sylow p G) [MOD 4] := by
    change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card (Sylow p G) [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using hm
  rw [hr] at heven hlt
  exact htest _ (Finset.mem_range.mpr hlt) hmod heven

end Erdos1160
