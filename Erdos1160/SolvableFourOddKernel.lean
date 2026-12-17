module

public import Erdos1160.NormalOddCore
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderFourAutomorphismInvolutions
import Erdos1160.SolvablePrimePowerCore
import Erdos1160.SelfCentralizingOddHall

/-! # Odd kernels of solvable groups with Sylow two subgroups of order four -/

@[expose] public section

namespace Erdos1160

private theorem normal_odd_eq_bot_quotient_largest {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (ho : Odd (Nat.card K))
    (hmax : ∀ D : Subgroup G, D.Normal → Odd (Nat.card D) → D ≤ K)
    (H : Subgroup (G ⧸ K)) [H.Normal] (hH : Odd (Nat.card H)) : H = ⊥ := by
  let π := QuotientGroup.mk' K
  let N := H.comap π
  let : N.Normal := Subgroup.normal_comap π
  have hi : N.index = H.index := H.index_comap_of_surjective (QuotientGroup.mk'_surjective K)
  have hn := N.card_mul_index
  have hk := K.card_mul_index
  rw [hi] at hn
  rw [Subgroup.index_eq_card, ← H.card_mul_index] at hk
  have hi_pos : 0 < H.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  have he : Nat.card N = Nat.card K * Nat.card H :=
    Nat.eq_of_mul_eq_mul_right hi_pos (by rw [hn, mul_assoc, hk])
  have hle := hmax N inferInstance (he ▸ ho.mul hH)
  rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) H]
  exact (Subgroup.map_eq_bot_iff N).mpr (by simpa [π] using hle)

private theorem card_four_odd_quotient {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    {u : ℕ} (hu : Odd u) (hX : Nat.card X = 4 * u)
    (htriv : ∀ H : Subgroup X, H.Normal → Odd (Nat.card H) → H = ⊥) :
    Nat.card X = 4 ∨ Nat.card X = 12 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 X := default
  let R := P.normalCore
  have hRnil (N : Subgroup X) (hn : N.Normal) (hnil : Group.IsNilpotent N) : N ≤ R := by
    let : N.Normal := hn
    let : Group.IsNilpotent N := hnil
    apply Subgroup.normal_le_normalCore.mpr
    apply IsPGroup.le_sylow_of_normal _ P
    apply (isPGroup_iff_primeFactors_card_subset (by decide : 2 ≠ 0)).mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    by_contra h
    have hp2 : p ≠ 2 := by rintro rfl; exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩)
    let : Fact p.Prime := ⟨hprime⟩
    obtain ⟨S, _, hne, hSn, hS⟩ := exists_normal_pgroup_le_of_dvd_card_normal_nilpotent N hd
    obtain ⟨b, hb⟩ := hS.exists_card_eq
    exact hne (htriv S hSn (hb ▸ (hprime.odd_of_ne_two hp2).pow))
  have hRC := centralizer_le_of_contains_normal_nilpotent R hRnil
  have hP : Nat.card P = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) hX hu.not_two_dvd_nat).1
  have hR : Nat.card R ∣ 4 := hP ▸ Subgroup.card_dvd_of_le P.normalCore_le
  have hAut : Nat.card (MulAut R) ∣ 6 := by
    have hcases : ∀ r ∈ Nat.divisors 4, r = 1 ∨ r = 2 ∨ r = 4 := by decide
    rcases hcases _ (Nat.mem_divisors.mpr ⟨hR, by decide⟩) with h | h | h
    · let : Subsingleton R := (Nat.card_eq_one_iff_unique.mp h).1
      rw [IsCyclic.card_mulAut, h]
      decide
    · let : IsCyclic R := isCyclic_of_prime_card (p := 2) h
      rw [IsCyclic.card_mulAut, h]
      decide
    · exact card_mulAut_order_four_dvd_six h
  let f := MulAut.conjNormal (H := R)
  have hk : Nat.card f.ker ∣ 4 :=
    (Subgroup.card_dvd_of_le (by simpa only [f, conjNormal_ker_eq_centralizer] using hRC)).trans hR
  have hr : Nat.card f.range ∣ 6 := f.range.card_subgroup_dvd_card.trans hAut
  have hdiv := Nat.mul_dvd_mul hk hr
  rw [Subgroup.card_ker_mul_card_range, hX] at hdiv
  have hu6 : u ∣ 6 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hdiv
  have hcases : ∀ j ∈ Nat.divisors 6, Odd j → j = 1 ∨ j = 3 := by decide
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hu6, by decide⟩) hu with rfl | rfl <;> omega

private theorem alternating_four_of_order_twelve_trivial_odd_core {X : Type*} [Group X] [Finite X]
    (hX : Nat.card X = 12) (htriv : ∀ H : Subgroup X, H.Normal → Odd (Nat.card H) → H = ⊥) :
    Nonempty (X ≃* alternatingGroup (Fin 4)) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 X := default
  let H : Subgroup X := P
  have hH : Nat.card H = 3 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 4) hX (by decide)).1
  have hn : ¬ H.Normal := by
    intro h
    have hb := htriv H h (hH ▸ (by decide : Odd 3))
    rw [hb, Subgroup.card_bot] at hH
    omega
  have hi := H.card_mul_index
  have hquot : Nat.card (X ⧸ H) = 4 := by
    rw [← H.index_eq_card]
    rw [hH, hX] at hi
    omega
  let e := (Finite.equivFin (X ⧸ H)).trans (finCongr hquot)
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom X (X ⧸ H))
  have hf : Function.Injective f := e.permCongrHom.injective.comp
    (injective_coset_action_of_prime_card H Nat.prime_three hH hn)
  let ef := MonoidHom.ofInjective hf
  have hcard : Nat.card f.range = 12 := (Nat.card_congr ef.toEquiv).symm.trans hX
  have hindex := f.range.card_mul_index
  rw [hcard, Nat.card_perm, Nat.card_fin] at hindex
  have hAlt : f.range = alternatingGroup (Fin 4) := Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by
    change 12 * f.range.index = 24 at hindex
    omega)
  exact ⟨ef.trans (MulEquiv.subgroupCongr hAlt)⟩

/-- A solvable group of order four times an odd number has a normal subgroup
of odd order with quotient of order four or isomorphic to the alternating group on four letters. -/
theorem exists_normal_odd_kernel_quotient_four_or_alternating_four {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {q : ℕ} (hq : Odd q) (hG : Nat.card G = 4 * q) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, Odd (Nat.card K) ∧
      (Nat.card (G ⧸ K) = 4 ∨ Nonempty ((G ⧸ K) ≃* alternatingGroup (Fin 4))) := by
  obtain ⟨K, hK, ho, hmax⟩ := exists_largest_normal_odd_subgroup (Q := G)
  let : K.Normal := hK
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).symm
  have hd : Nat.card K ∣ q := (hc.pow_right 2).dvd_of_dvd_mul_left (hG ▸ K.card_subgroup_dvd_card)
  obtain ⟨u, rfl⟩ := hd
  have hu : Odd u := hq.of_dvd_nat (dvd_mul_left _ _)
  have hX : Nat.card (G ⧸ K) = 4 * u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [← Subgroup.index_eq_card, K.card_mul_index, hG]
    ring
  have htriv (H : Subgroup (G ⧸ K)) (hn : H.Normal) (h : Odd (Nat.card H)) : H = ⊥ :=
    normal_odd_eq_bot_quotient_largest K ho hmax H h
  refine ⟨K, hK, ho, ?_⟩
  exact (card_four_odd_quotient hu hX htriv).imp_right fun htwelve =>
    alternating_four_of_order_twelve_trivial_odd_core htwelve htriv

/-- A solvable group of order four times an odd number has a normal subgroup
of odd order with quotient of order four or twelve. -/
theorem exists_normal_odd_kernel_quotient_four_or_twelve {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {q : ℕ} (hq : Odd q) (hG : Nat.card G = 4 * q) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, Odd (Nat.card K) ∧
      (Nat.card (G ⧸ K) = 4 ∨ Nat.card (G ⧸ K) = 12) := by
  obtain ⟨K, hK, ho, h⟩ := exists_normal_odd_kernel_quotient_four_or_alternating_four hq hG
  refine ⟨K, hK, ho, h.imp_right fun ⟨e⟩ => ?_⟩
  exact (Nat.card_congr e.toEquiv).trans (alternatingGroup.card_of_card_eq_four (by simp))

end Erdos1160

/-- info: 'Erdos1160.exists_normal_odd_kernel_quotient_four_or_twelve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_odd_kernel_quotient_four_or_twelve

/-- info: 'Erdos1160.exists_normal_odd_kernel_quotient_four_or_alternating_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_odd_kernel_quotient_four_or_alternating_four
