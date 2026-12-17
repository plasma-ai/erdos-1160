module

public import Erdos1160.CyclicSylowCoreNormal
public import Erdos1160.PrimeCubeQuotient
public import Erdos1160.PrimeMatrixActionCount
public import Erdos1160.SolvablePrimePowerCore

/-!
# The nonnormal ternary Sylow branch at odd part twenty-seven
-/

@[expose] public section

namespace Erdos1160

variable {Q : Type*} [Group Q] [Finite Q]

local instance ternaryPlaneCorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance ternaryPlaneCorePrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The nonnormal Sylow three case in a solvable binary-core-free group
of odd part twenty-seven has a self-centralizing elementary plane core. -/
theorem ternary_plane_core_of_solvable_odd_twenty_seven_of_nonnormal_sylow_three
    [Group.IsSolvable Q] {u : ℕ} (S : Sylow 3 Q) (hQ : Nat.card Q = 2 ^ u * 27)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (hS : ¬ S.toSubgroup.Normal) :
    Nat.card S.normalCore = 9 ∧
      Nonempty (S.normalCore ≃* Multiplicative (Fin 2 → ZMod 3)) ∧
      Subgroup.centralizer (S.normalCore : Set Q) = S.normalCore ∧
      Nat.card (Q ⧸ S.normalCore) = 2 ^ u * 3 ∧ u ≤ 4 ∧
      (∀ T : Sylow 3 (Q ⧸ S.normalCore), ¬ T.toSubgroup.Normal) ∧
      ∃ f : Q ⧸ S.normalCore →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
        Function.Injective f := by
  let R := S.normalCore
  have hQp : Nat.card Q = 2 ^ u * 3 ^ 3 := hQ
  have hc : Subgroup.centralizer (R : Set Q) ≤ R :=
    centralizer_le_of_contains_normal_nilpotent R fun N hN hNil => by
      let : N.Normal := hN
      let : Group.IsNilpotent N := hNil
      exact normal_nilpotent_le_sylowCore_of_card_two_pow_mul_prime_pow S hQp hcore N
  have hcyc : ¬ IsCyclic R := fun h =>
    hS (sylow_normal_of_isCyclic_normalCore_of_centralizer_le S h hc)
  have htwo : ¬ 3 ∣ 2 ^ u :=
    fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hSCard : Nat.card S = 3 ^ 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (hQp.trans (mul_comm _ _)) htwo).1
  obtain ⟨r, hR⟩ := (S.isPGroup'.to_le S.normalCore_le).exists_card_eq
  change Nat.card R = 3 ^ r at hR
  have hrLe : r ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp <| by
    rw [← hR, ← hSCard]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion S.normalCore_le)
      (Subgroup.inclusion_injective S.normalCore_le)
  have hrNe : r ≠ 3 := by
    intro hr
    have heq : R = S.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge S.normalCore_le (by rw [hR, hSCard, hr])
    exact hS (heq ▸ (inferInstance : R.Normal))
  have hr : r = 2 := by
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | h
    · exact (hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨1, by simp [hR]⟩)).elim
    · exact (hcyc (isCyclic_of_prime_card (p := 3) (by simpa only [pow_one] using hR))).elim
    · exact h
  have hRCard : Nat.card R = 9 := by rw [hR, hr]; decide
  let K := Fin (Nat.card R)
  let eK := Finite.equivFin R
  let groupK := eK.symm.group
  let : Mul K := eK.symm.mul
  let j := eK.symm.mulEquiv.symm
  have hK : Nat.card K = 3 ^ 2 := (Nat.card_fin _).trans hRCard
  have he : Nonempty (R ≃* Multiplicative (Fin 2 → ZMod 3)) := by
    rcases @mulEquiv_prime_square_models K groupK inferInstance 3 Nat.prime_three hK with hC | hE
    · obtain ⟨e⟩ := hC
      exact (hcyc ((j.trans e).isCyclic.mpr inferInstance)).elim
    · obtain ⟨e⟩ := hE
      let c := AddEquiv.toMultiplicative ((LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).symm.toAddEquiv)
      exact ⟨j.trans (e.trans c)⟩
  obtain ⟨e⟩ := he
  let : IsMulCommutative R := ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hcentral : Subgroup.centralizer (R : Set Q) = R :=
    le_antisymm hc (Subgroup.le_centralizer R)
  have hQU : Nat.card (Q ⧸ R) = 2 ^ u * 3 := by
    have hmul := R.card_eq_card_quotient_mul_card_subgroup
    rw [hQ, hRCard, show (27 : ℕ) = 3 * 9 by decide, ← mul_assoc] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 9) hmul.symm
  obtain ⟨a, ha⟩ := exists_quotient_injective_mulAut_of_selfCentralizing R hcentral
  let lin := (primeCoordinateMulAutEquivGL 3 2).toMonoidHom.comp (MulAut.congr e).toMonoidHom
  let f := lin.comp a
  have hf : Function.Injective f := (primeCoordinateMulAutEquivGL 3 2).injective.comp
    ((MulAut.congr e).injective.comp ha)
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 2 ^ 4 * 3 := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card, Fin.prod_univ_two]
    decide +kernel
  have hpow : 2 ^ u * 3 ∣ 2 ^ 4 * 3 := by
    simpa only [hQU, hGL] using Subgroup.card_dvd_of_injective f hf
  have hu : u ≤ 4 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)).mp hpow)
  have hnon (T : Sylow 3 (Q ⧸ R)) : ¬ T.toSubgroup.Normal := by
    intro hT
    let : T.toSubgroup.Normal := hT
    have h3 : 3 ∣ Nat.card (Q ⧸ R) := by rw [hQU]; exact dvd_mul_left _ _
    exact T.ne_bot_of_dvd_card h3
      (normal_pgroup_eq_bot_sylowCore_quotient S T.toSubgroup T.isPGroup')
  exact ⟨hRCard, ⟨e⟩, hcentral, hQU, hu, hnon, f, hf⟩

end Erdos1160

/-- info: 'Erdos1160.ternary_plane_core_of_solvable_odd_twenty_seven_of_nonnormal_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ternary_plane_core_of_solvable_odd_twenty_seven_of_nonnormal_sylow_three
