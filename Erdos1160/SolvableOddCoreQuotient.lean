module

public import Erdos1160.NormalOddHallQuotient
public import Erdos1160.SylowCore

/-!
# Bounded Sylow-core quotients at odd part nine or fifteen
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G]

/-- The quotient by the core of a Sylow subgroup has no nontrivial normal subgroup
of prime-power order for that prime. -/
theorem normal_pgroup_eq_bot_sylowCore_quotient {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (N : Subgroup (G ⧸ P.normalCore)) [N.Normal] (hN : IsPGroup p N) : N = ⊥ := by
  let K := P.normalCore
  let π := QuotientGroup.mk' K
  let : (N.comap π).Normal := Subgroup.normal_comap π
  have hK : IsPGroup p K := P.isPGroup'.to_le P.normalCore_le
  have hπ : IsPGroup p π.ker := (QuotientGroup.ker_mk' K).symm ▸ hK
  have hpre : IsPGroup p (N.comap π) := hN.comap_of_ker_isPGroup π hπ
  have hle : N.comap π ≤ K := Subgroup.normal_le_normalCore.mpr (hpre.le_sylow_of_normal P)
  have hpre_eq : N.comap π = K := le_antisymm hle (QuotientGroup.le_comap_mk' K N)
  calc
    N = (N.comap π).map π := (Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective K) N).symm
    _ = K.map π := congrArg (fun R : Subgroup G => R.map π) hpre_eq
    _ = ⊥ := (Subgroup.map_eq_bot_iff K).mpr (by simp [π])

variable [Finite G]

local instance solvableOddCoreQuotientPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- In the solvable case the Sylow 2-core quotient has order at most 144 or 120,
respectively, and keeps the odd part. -/
theorem exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen
    [Group.IsSolvable G] (P : Sylow 2 G) {a q : ℕ} (hq : q = 9 ∨ q = 15)
    (hG : Nat.card G = 2 ^ a * q) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * q ∧
      b ≤ (if q = 9 then 4 else 3) := by
  have hqodd : ¬ 2 ∣ q := by rcases hq with rfl | rfl <;> decide
  obtain ⟨b, hba, hcard, _⟩ := exists_card_sylow_core_quotient P hG hqodd
  have hcore (N : Subgroup (G ⧸ P.normalCore)) (hN : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ :=
    normal_pgroup_eq_bot_sylowCore_quotient P N hp
  refine ⟨b, hba, hcard, ?_⟩
  rcases hq with rfl | rfl
  · exact exponent_le_four_of_solvable_odd_nine hcard hcore
  · exact exponent_le_three_of_solvable_odd_fifteen hcard hcore

end Erdos1160

/-- info: 'Erdos1160.exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen
