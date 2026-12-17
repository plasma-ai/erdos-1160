module

public import Erdos1160.FourSylowThree
public import Erdos1160.OrderThirty
public import Erdos1160.OrderTwicePrimeSquare
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# A normal Sylow five subgroup at order ninety

Six Sylow five subgroups would give a degree-six action with a kernel of
order one or three. A faithful action cannot contain the cyclic normalizer
of order fifteen. Otherwise the normal Sylow five subgroup of the quotient
of order thirty lifts to a normal subgroup of order fifteen.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private theorem isCyclic_of_card_fifteen {H : Type} [Group H] [Finite H] (hH : Nat.card H = 15) :
    IsCyclic H := by
  let A := FiniteGrp.of H
  let B := FiniteGrp.of (Multiplicative (ZMod 15))
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 15}
  have hB : Nat.card B = 15 := by
    change Nat.card (Multiplicative (ZMod 15)) = 15
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let x : X := ⟨cls A, ⟨A, hH, rfl⟩⟩
  let y : X := ⟨cls B, ⟨B, hB, rfl⟩⟩
  let : Finite X := (classes_finite 15).to_subtype
  let : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by change g 15 ≤ 1; rw [g_fifteen])
  have hxy : cls A = cls B := congrArg Subtype.val (Subsingleton.elim x y)
  obtain ⟨e⟩ := (cls_eq_iff A B).mp hxy
  let : IsCyclic B := inferInstanceAs (IsCyclic (Multiplicative (ZMod 15)))
  exact isCyclic_of_surjective e.symm e.symm.surjective

private theorem not_order_fifteen_perm_six (s : Perm (Fin 6)) : orderOf s ≠ 15 := by
  intro h
  have hsum : s.cycleType.sum ≤ 6 := by simpa using s.sum_cycleType_le
  have hlen (n : ℕ) (hn : n ∈ s.cycleType) : n = 3 ∨ n = 5 := by
    have hlo := Equiv.Perm.one_lt_of_mem_cycleType hn
    have hhi := (Multiset.le_sum_of_mem hn).trans hsum
    have hd := Multiset.dvd_lcm hn
    rw [s.lcm_cycleType, h] at hd
    interval_cases n
    all_goals norm_num at *
  have h3 : 3 ∈ s.cycleType := by
    by_contra h3
    have hd : s.cycleType.lcm ∣ 5 := Multiset.lcm_dvd.mpr fun n hn =>
      dvd_of_eq ((hlen n hn).resolve_left (fun hn' => h3 (hn' ▸ hn)))
    rw [s.lcm_cycleType, h] at hd
    norm_num at hd
  have h5 : 5 ∈ s.cycleType := by
    by_contra h5
    have hd : s.cycleType.lcm ∣ 3 := Multiset.lcm_dvd.mpr fun n hn =>
      dvd_of_eq ((hlen n hn).resolve_right (fun hn' => h5 (hn' ▸ hn)))
    rw [s.lcm_cycleType, h] at hd
    norm_num at hd
  have h5' : 5 ∈ s.cycleType.erase 3 := by
    rwa [← Multiset.cons_erase h3, Multiset.mem_cons, or_iff_right (by decide : 5 ≠ 3)] at h5
  have hlast := Multiset.le_sum_of_mem h5'
  rw [← Multiset.cons_erase h3, Multiset.sum_cons] at hsum
  omega

/-- Every group of order ninety has a normal subgroup of order five. -/
theorem exists_normal_five_of_card_ninety {G : Type} [Group G] [Finite G] (hG : Nat.card G = 90) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := Classical.choice inferInstance
  have hP (Q : Sylow 5 G) : Nat.card Q = 5 ∧ Q.index = 18 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 18) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 18 := (hP P).2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 5 G
  have hb := Nat.le_of_dvd (by decide : 0 < 18) hd
  have hcases : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
    interval_cases h : Nat.card (Sylow 5 G)
    all_goals norm_num [h, Nat.ModEq] at *
  rcases hcases with h | h
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 5 G)
  let K := f.ker
  let N := Subgroup.normalizer (P : Set G)
  have hKN : K ≤ N := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 5 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hN : Nat.card N = 15 := by
    have he := N.card_mul_index
    have hi : N.index = 6 := P.card_eq_index_normalizer.symm.trans h
    rw [hi, hG] at he
    omega
  have hKd : Nat.card K ∣ 15 := hN ▸ Subgroup.card_dvd_of_le hKN
  have hKnd : ¬ 5 ∣ Nat.card K := not_dvd_card_sylow_action_ker_of_card_eq_prime
    (fun R => (hP R).1) (by rw [h]; decide)
  have hKcases : Nat.card K = 1 ∨ Nat.card K = 3 := by
    have hKle := Nat.le_of_dvd (by decide : 0 < 15) hKd
    interval_cases he : Nat.card K
    all_goals norm_num [he] at *
  rcases hKcases with hK | hK
  · let e : Sylow 5 G ≃ Fin 6 := (Finite.equivFin (Sylow 5 G)).trans (finCongr h)
    let ψ := e.permCongrHom.toMonoidHom.comp f
    have hψ : Function.Injective ψ := e.permCongrHom.injective.comp
      ((MonoidHom.ker_eq_bot_iff f).mp (K.eq_bot_of_card_eq hK))
    let : IsCyclic N := isCyclic_of_card_fifteen hN
    obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
    have hz' : orderOf (z : G) = 15 := (Subgroup.orderOf_coe z).trans (hz.trans hN)
    exact (not_order_fifteen_perm_six (ψ z) ((orderOf_injective ψ hψ _).trans hz')).elim
  · have hquot : Nat.card (G ⧸ K) = 30 := by
      have hm := K.card_mul_index
      rw [hK, K.index_eq_card, hG] at hm
      omega
    obtain ⟨T, hTnormal, hT⟩ := exists_normal_five_of_card_thirty hquot
    let S := T.comap (QuotientGroup.mk' K)
    let : S.Normal := hTnormal.comap _
    have hSi : S.index = 6 := by
      rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective K), T.index_eq_card_div, hquot, hT]
    have hS : Nat.card S = 15 := by
      have hh := S.card_mul_index
      rw [hSi, hG] at hh
      omega
    obtain ⟨R, hRnormal, hR⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_five
      (by decide : 0 < 3) (by decide) hS
    let R' : Sylow 5 S := Sylow.ofCard R (by rw [hR, hS]; decide +kernel)
    let : R.Characteristic := R'.characteristic_of_normal hRnormal
    exact ⟨R.map S.subtype, inferInstance,
      (Nat.card_congr (R.equivMapOfInjective S.subtype Subtype.val_injective).toEquiv).symm.trans hR⟩

/-- The normal-prime count gives at most ninety classes at order ninety. -/
theorem g_ninety_le_ninety : g 90 ≤ 90 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 90} =
      {G : FiniteGrp.{0} | Nat.card G = 90 ∧ HasNormalPrime 5 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_five_of_card_ninety h⟩, And.left⟩
  calc
    g 90 = gWith (HasNormalPrime 5) 90 := by unfold g gWith; rw [horders]
    _ ≤ 18 * g 18 := normal_prime_classes_le 5 18 (by decide)
    _ ≤ 90 := Nat.mul_le_mul_left 18 g_eighteen_le_five

/-- info: 'Erdos1160.g_ninety_le_ninety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_ninety_le_ninety

end Erdos1160
