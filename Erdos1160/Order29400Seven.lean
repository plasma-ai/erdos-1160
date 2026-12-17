module

public import Erdos1160.UniquePrime
import Erdos1160.External.Burnside.Burnside
import all Erdos1160.UniquePrime

/-!
# A Sylow seven-subgroup normalized by a Sylow three-normalizer

At order 29400 suppose a Sylow three-subgroup has centralizer of
order 21 or 84. The unique subgroup of order seven in the centralizer
is invariant under the three-normalizer. Its own centralizer contains
a unique Sylow seven-subgroup, by the Sylow congruences and the
exclusion of prime-power conjugacy classes.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order29400

local instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {G : Type} [Group G] [Fintype G]

private theorem line (P : Sylow 3 G) (hC : Nat.card (centralizer (P : Set G)) = 21 ∨
    Nat.card (centralizer (P : Set G)) = 84) :
    ∃ R : Subgroup G, Nat.card R = 7 ∧ R ≤ centralizer (P : Set G) ∧
      normalizer (P : Set G) ≤ normalizer (R : Set G) := by
  let K := centralizer (P : Set G)
  obtain ⟨R, hr, hR⟩ : ∃ R : Subgroup G, Nat.card R = 7 ∧
      ∀ x : G, x ∈ K → orderOf x = 7 → R = zpowers x := by
    rcases hC with h | h
    · exact UniquePrime.unique (p := 7) K (a := 3) h (by decide) (by decide)
    · exact UniquePrime.unique (p := 7) K (a := 12) h (by decide) (by decide)
  have hd : 7 ∣ Nat.card K := by
    dsimp only [K]
    rcases hC with h | h <;> rw [h] <;> decide
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 7 hd
  have ho := (Subgroup.orderOf_coe x).trans hx
  refine ⟨R, hr, by rw [hR x x.property ho]; exact zpowers_le.mpr x.property, fun g hg => ?_⟩
  apply mem_normalizer_iff_map_conj_eq.mpr
  conv_lhs => rw [hR _ x.property ho, MonoidHom.map_zpowers]
  have hconj := (normal_subgroupOf_iff (centralizer_le_normalizer (P : Set G))).mp
    (normal_subgroupOf_centralizer_normalizer _) x g x.property hg
  exact (hR _ hconj (((MulAut.conj g).orderOf_eq x.val).trans ho)).symm

variable [IsSimpleGroup G]

private theorem index_bound (hG : Nat.card G = 29400) (R : Subgroup G) (hr : Nat.card R = 7) :
    13 < (normalizer (R : Set G)).index := by
  let N := normalizer (R : Set G)
  have hn : N ≠ ⊤ := by
    intro he
    let : R.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h
    · rw [h, card_bot] at hr; contradiction
    · rw [h, card_top, hG] at hr; contradiction
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal N.normalCore).resolve_right
    (fun he => hn (top_le_iff.mp (he ▸ N.normalCore_le)))
  have hfac := N.index_normalCore_dvd_factorial_index
  rw [hcore, index_bot, hG] at hfac
  exact lt_of_not_ge fun h => (by decide +kernel : ¬ 29400 ∣ Nat.factorial 13)
    (hfac.trans (Nat.factorial_dvd_factorial h))

set_option maxRecDepth 8192 in
private theorem local_counts :
    ∀ m ∈ (29400 : ℕ).divisors, 13 < 29400 / m →
      ∀ d ∈ ({42, 168} : Finset ℕ), d ∣ m → m / d ≡ 1 [MOD 3] →
        ∀ v ∈ m.divisors, 49 ∣ v → 3 ∣ v → 29400 / v ≠ 25 →
          ∀ r ∈ (v / 49).divisors, r ≡ 1 [MOD 7] → r = 1 := by decide +kernel

theorem seven_normalized (hG : Nat.card G = 29400) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 3 G) (hP : Nat.card P = 3)
    (hC : Nat.card (centralizer (P : Set G)) = 21 ∨ Nat.card (centralizer (P : Set G)) = 84)
    (hN : Nat.card (normalizer (P : Set G)) = 42 ∨ Nat.card (normalizer (P : Set G)) = 168) :
    ∃ S : Sylow 7 G, Nat.card S = 49 ∧ normalizer (P : Set G) ≤ normalizer (S : Set G) ∧
      7 ∣ Nat.card (S.toSubgroup ⊓ centralizer (P : Set G) : Subgroup G) := by
  classical
  obtain ⟨R, hr, hrc, hle⟩ := line P hC
  let N := normalizer (R : Set G)
  let C := centralizer (R : Set G)
  let M := normalizer (P : Set G)
  have hpc : P.toSubgroup ≤ C := fun x hx => mem_centralizer_iff.mpr fun y hy =>
    (mem_centralizer_iff.mp (hrc hy) x hx).symm
  have hcn : C ≤ N := centralizer_le_normalizer _
  let T := P.subtype (hpc.trans hcn)
  have hcount : Nat.card N / Nat.card M ≡ 1 [MOD 3] := by
    have he : Nat.card (normalizer (T : Set N)) = Nat.card M := by
      rw [show normalizer (T : Set N) = M.subgroupOf N from
        (subgroupOf_normalizer_eq (hpc.trans hcn)).symm]
      exact Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv
    rw [← he, ← (normalizer (T : Set N)).card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos,
      ← T.card_eq_index_normalizer]
    exact card_sylow_modEq_one 3 N
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := R) 7 (hr.symm ▸ dvd_rfl)
  let z := a.val
  have hz : orderOf z = 7 := (orderOf_coe a).trans ha
  have hgen : zpowers z = R := eq_of_le_of_card_ge (zpowers_le.mpr a.property)
    (by rw [Nat.card_zpowers, hz, hr])
  have hcent : C = centralizer ({z} : Set G) := by
    dsimp only [C]
    rw [← hgen, zpowers_eq_closure, centralizer_closure]
  have hn25 : 29400 / Nat.card C ≠ 25 := by
    have he : Nat.card (ConjClasses.mk z).carrier * Nat.card C = 29400 := by
      rw [hcent, ConjClasses.nat_card_carrier_mul_card_centralizer, hG]
    rw [← he, Nat.mul_div_cancel _ Nat.card_pos]
    have hab : ¬ IsMulCommutative G := fun h => by
      let : IsMulCommutative G := h
      exact hns inferInstance
    exact fun h => not_isSimpleGroup_of_conjClasses_card_eq_prime_pow hab
      (by decide : Nat.Prime 5) (show z ≠ 1 by intro h; simp [h] at hz) (k := 2) h
  obtain ⟨S, hrs⟩ := (IsPGroup.of_card (show Nat.card R = 7 ^ 1 from hr)).exists_le_sylow
  have hs : Nat.card S = 49 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 600) hG (by decide)).1
  let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 7) hs
  have hsc : S.toSubgroup ≤ C := fun x hx => mem_centralizer_iff.mpr fun y hy =>
    congrArg Subtype.val ((inferInstance : IsMulCommutative S).is_comm.comm
      ⟨y, hrs hy⟩ ⟨x, hx⟩)
  let U := S.subtype hsc
  have hi : 13 < 29400 / Nat.card N := by
    rw [← hG, ← N.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
    exact index_bound hG R hr
  have hv : Nat.card U = 49 :=
    (Nat.card_congr (subgroupOfEquivOfLe hsc).toEquiv).trans hs
  have hu : Nat.card (Sylow 7 C) = 1 := by
    refine local_counts (Nat.card N) (Nat.mem_divisors.mpr
      ⟨hG ▸ N.card_subgroup_dvd_card, by decide⟩) hi (Nat.card M)
      (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hN)
      (card_dvd_of_le hle) hcount _ (Nat.mem_divisors.mpr
      ⟨card_dvd_of_le hcn, Nat.card_pos.ne'⟩) (hs ▸ card_dvd_of_le hsc)
      (hP ▸ card_dvd_of_le hpc) hn25 _ ?_ (card_sylow_modEq_one 7 C)
    rw [← hv, ← U.toSubgroup.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
    exact Nat.mem_divisors.mpr ⟨U.card_dvd_index, U.toSubgroup.index_ne_zero_of_finite⟩
  have hd := card_dvd_of_le (le_inf hrs hrc)
  rw [hr] at hd
  refine ⟨S, hs, ?_, hd⟩
  intro g hg
  apply Sylow.smul_eq_iff_mem_normalizer.mp
  have hl : (g • S : Sylow 7 G).toSubgroup ≤ C := by
    intro x hx
    change x ∈ ((g • S : Sylow 7 G) : Set G) at hx
    rw [Sylow.coe_smul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (normal_subgroupOf_iff hcn).mp (normal_subgroupOf_centralizer_normalizer _)
      y g (hsc hy) (hle hg)
  exact Sylow.subtype_injective ((Nat.card_eq_one_iff_unique.mp hu).1.elim
    ((g • S : Sylow 7 G).subtype hl) U)

end Erdos1160.Order29400
