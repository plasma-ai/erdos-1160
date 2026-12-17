module

public import Erdos1160.SolvableOddCoreQuotient

/-!
# The odd prime core of a solvable Sylow two-core quotient
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

local instance solvablePrimePowerCorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A normal subgroup of a finite solvable group contains its centralizer
if it contains every normal nilpotent subgroup. -/
theorem centralizer_le_of_contains_normal_nilpotent [Group.IsSolvable G]
    (R : Subgroup G) [R.Normal]
    (hR : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ R) :
    Subgroup.centralizer (R : Set G) ≤ R := by
  let C := Subgroup.centralizer (R : Set G)
  let H := C ⊓ R
  let : H.Normal := inferInstanceAs (C ⊓ R).Normal
  by_contra hCR
  let π := QuotientGroup.mk' H
  have hCmap : (C.map π).Normal := (inferInstance : C.Normal).map π
    (QuotientGroup.mk'_surjective H)
  have hCmap_ne : C.map π ≠ ⊥ := by
    intro hc
    have hCH : C ≤ H := by simpa [π] using (Subgroup.map_eq_bot_iff C).mp hc
    exact hCR (hCH.trans (show H ≤ R from inf_le_right))
  obtain ⟨S, hS⟩ := exists_minimal_of_wellFoundedLT
    (fun N : Subgroup (G ⧸ H) => N.Normal ∧ N ≠ ⊥ ∧ N ≤ C.map π)
    ⟨C.map π, hCmap, hCmap_ne, le_rfl⟩
  let : S.Normal := hS.prop.1
  have hSab : IsMulCommutative S := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    by_contra hn
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hS.prop.2.1
    exact hlt.not_ge (hS.le_of_le ⟨Subgroup.commutator_normal S S, hn,
      hlt.le.trans hS.prop.2.2⟩ hlt.le)
  let V := S.comap π
  let : V.Normal := Subgroup.normal_comap π
  have hVC : V ≤ C := calc
    V ≤ (C.map π).comap π := Subgroup.comap_mono hS.prop.2.2
    _ = C := by simp [π, sup_of_le_right (show H ≤ C from inf_le_left)]
  let f : V →* S := (π.comp V.subtype).codRestrict S fun x => x.property
  let : IsMulCommutative S := hSab
  let : Group.IsNilpotent V := Subgroup.isNilpotent_of_ker_le_center f (by
    intro x hx
    have hπx : π (x : G) = 1 := congrArg Subtype.val hx
    have hxH : (x : G) ∈ H := by simpa [π] using hπx
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext
      (hVC y.property (x : G) (show (x : G) ∈ R from hxH.2)).symm)
  have hVH : V ≤ H := le_inf hVC (hR V inferInstance inferInstance)
  have hVmap : V.map π = S :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) S
  have hmap_bot : V.map π = ⊥ := (Subgroup.map_eq_bot_iff V).mpr (by simpa [π] using hVH)
  exact hS.prop.2.1 (hVmap.symm.trans hmap_bot)

/-- If there is no nontrivial normal 2-subgroup, a normal nilpotent subgroup
at order `2^a * p^e` lies in the normal core of a Sylow `p` subgroup. -/
theorem normal_nilpotent_le_sylowCore_of_card_two_pow_mul_prime_pow
    {p a e : ℕ} [Fact p.Prime] (P : Sylow p G) (hG : Nat.card G = 2 ^ a * p ^ e)
    (hcore : ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥)
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] : N ≤ P.normalCore := by
  have hp : p.Prime := Fact.out
  have hcop : (Nat.card N).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot N hcore)).symm
  have hdiv : Nat.card N ∣ p ^ e :=
    (hcop.pow_right a).dvd_of_dvd_mul_left (hG ▸ N.card_subgroup_dvd_card)
  obtain ⟨d, _, hcard⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  exact Subgroup.normal_le_normalCore.mpr ((IsPGroup.of_card hcard).le_sylow_of_normal P)

/-- After factoring out the Sylow two-core, the largest normal `p`-subgroup
of a solvable group of order `2^a * p^e` contains its centralizer. -/
theorem exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient
    [Group.IsSolvable G] {p a e : ℕ} [Fact p.Prime] (P : Sylow 2 G)
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p ^ e) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ^ e ∧
      ∃ (S : Sylow p (G ⧸ P.normalCore)) (r : ℕ), r ≤ e ∧ Nat.card S.normalCore = p ^ r ∧
        Subgroup.centralizer (S.normalCore : Set (G ⧸ P.normalCore)) ≤ S.normalCore := by
  have hp : p.Prime := Fact.out
  let Q := G ⧸ P.normalCore
  let : Group.IsSolvable Q := (isSolvable_iff_sylow_core_quotient P).1 inferInstance
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨b, hb, hQ, _⟩ := exists_card_sylow_core_quotient P hG hodd.not_two_dvd_nat
  have hcore (N : Subgroup Q) (hN : N.Normal) (hNtwo : IsPGroup 2 N) : N = ⊥ :=
    normal_pgroup_eq_bot_sylowCore_quotient P N hNtwo
  let S : Sylow p Q := Classical.choice inferInstance
  let R := S.normalCore
  have hRp : IsPGroup p R := S.isPGroup'.to_le S.normalCore_le
  obtain ⟨r, hr⟩ := hRp.exists_card_eq
  have hnodiv : ¬ p ∣ 2 ^ b := fun hd =>
    hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  have hS := (sylow_card_index_of_card_eq_prime_pow_mul S
    (hQ.trans (mul_comm _ _)) hnodiv).1
  have hre : r ≤ e := (Nat.pow_le_pow_iff_right hp.one_lt).mp <| by
    rw [← hr, ← hS]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion S.normalCore_le)
      (Subgroup.inclusion_injective S.normalCore_le)
  refine ⟨b, hb, hQ, S, r, hre, hr, centralizer_le_of_contains_normal_nilpotent R ?_⟩
  intro N hN hNil
  let : N.Normal := hN
  let : Group.IsNilpotent N := hNil
  exact normal_nilpotent_le_sylowCore_of_card_two_pow_mul_prime_pow S hQ hcore N

end Erdos1160

/-- info: 'Erdos1160.centralizer_le_of_contains_normal_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralizer_le_of_contains_normal_nilpotent

/-- info: 'Erdos1160.normal_nilpotent_le_sylowCore_of_card_two_pow_mul_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_nilpotent_le_sylowCore_of_card_two_pow_mul_prime_pow

/-- info: 'Erdos1160.exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient
